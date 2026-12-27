import Collatz.RamSignedBox.Statement

/-! Port of the v3 box argument. Each block is evaluated in the kernel. -/
namespace Collatz.RamSignedBox

theorem advance (x : Int) (n : Nat) : atTime (step x) n = atTime x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

theorem addTime (x : Int) (m n : Nat) :
    atTime x (m+n) = atTime (atTime x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- Check at most k future sites. Exiting the box is a witness, not an edge. -/
private def seek (a : Nat) (y : Int) : Nat → Bool
  | 0 => false
  | k+1 =>
    let z := step y
    decide (z.natAbs < a ∨ 9464 < z.natAbs) || seek a z k

private def test (x : Int) : Bool :=
  decide (x ∈ centers) || seek x.natAbs x 59

private def both (i : Nat) : Bool :=
  test (.ofNat (i+1)) && test (.negSucc i)


private def block (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => both (lo + k) && block lo k

private theorem unpack {u v : Bool} (h : (u && v) = true) : u = true ∧ v = true := by
  cases u <;> cases v <;> first | exact ⟨rfl, rfl⟩ | cases h

private def Valid (lo len : Nat) : Prop :=
  ∀ i, lo ≤ i → i < lo + len → both i = true

private theorem valid_block {lo len : Nat} (h : block lo len = true) : Valid lo len := by
  intro i hi hlt
  induction len with
  | zero => exact False.elim (Nat.not_le_of_lt hlt hi)
  | succ k ih =>
    have hp := unpack (u := both (lo + k)) (v := block lo k) h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hl => exact ih hp.2 hl
    | inr he => exact he.symm ▸ hp.1

private theorem glue {lo : Nat} (n m : Nat)
    (l : Valid lo n) (r : Valid (lo+n) m) : Valid lo (n+m) := by
  intro i hi hlt
  cases Nat.lt_or_ge i (lo+n) with
  | inl h => exact l i hi h
  | inr h => exact r i h (Nat.add_assoc lo n m ▸ hlt)

-- 64 blocks of 128, eight of 128 and two of 124. Both signs at each index.
set_option maxHeartbeats 24000000 in
theorem checked_blocks : Valid 0 9464 := by
  apply glue 8192 1272
  · apply glue 4096 4096
    all_goals apply glue 2048 2048
    all_goals apply glue 1024 1024
    all_goals apply glue 512 512
    all_goals apply glue 256 256
    all_goals apply glue 128 128
    all_goals apply valid_block
    all_goals decide +kernel
  · apply glue 1024 248
    · apply glue 512 512
      all_goals apply glue 256 256
      all_goals apply glue 128 128
      all_goals apply valid_block
      all_goals decide +kernel
    · apply glue 124 124
      all_goals apply valid_block
      all_goals decide +kernel

private theorem seek_sound (a : Nat) (y : Int) (k : Nat) (h : seek a y k = true) :
    ∃ t, 0 < t ∧ t ≤ k ∧ ((atTime y t).natAbs < a ∨ 9464 < (atTime y t).natAbs) := by
  induction k generalizing y with
  | zero => cases h
  | succ k ih =>
    let p := (step y).natAbs < a ∨ 9464 < (step y).natAbs
    change (decide p || seek a (step y) k) = true at h
    cases u : decide p with
    | true => exact ⟨1,by omega,by omega,of_decide_eq_true u⟩
    | false =>
      rw [u] at h
      obtain ⟨t,_,ht,w⟩ := ih (step y) h
      rw [advance] at w
      exact ⟨t+1,by omega,by omega,w⟩

theorem descent (x : Int) (bound : x.natAbs ≤ 9464) :
    x ∈ centers ∨ ∃ t, 0 < t ∧ t ≤ 59 ∧
      ((atTime x t).natAbs < x.natAbs ∨ 9464 < (atTime x t).natAbs) := by
  have h : test x = true := by
    cases x with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ i => exact (unpack (checked_blocks i (Nat.zero_le _) bound)).1
    | negSucc i => exact (unpack (checked_blocks i (Nat.zero_le _) bound)).2
  unfold test at h
  cases u : decide (x ∈ centers) with
  | true => exact Or.inl (of_decide_eq_true u)
  | false =>
    rw [u] at h
    exact Or.inr (seek_sound _ _ _ h)

/-- One lap of explicit states, with a primitive period check at every rotation. -/
abbrev ValidRow (a : Row) : Prop :=
  0 < a.len ∧ a.nodes.length = a.len ∧ a.start ∈ a.nodes ∧
  a.nodes = (List.range a.len).map (atTime a.start) ∧
  a.bits = a.nodes.map (fun y => y % 2) ∧
  (∀ y ∈ a.nodes, y.natAbs ≤ 9464 ∧ step y ∈ a.nodes ∧ atTime y a.len = y ∧
     ∀ i ∈ List.range a.len, atTime y i = y → i = 0)

theorem rows : ∀ a ∈ table, ValidRow a := by decide +kernel

theorem census :
    table.map Row.start = centers ∧ centers.Nodup ∧ table.length = 5 ∧
    vertices.length = 18 ∧ vertices.Nodup := by decide +kernel

theorem listed_closed {a : Row} (ha : a ∈ table) {x : Int} (hx : x ∈ a.nodes)
    (n : Nat) : atTime x n ∈ a.nodes := by
  have u := (rows a ha).2.2.2.2.2
  induction n with
  | zero => exact hx
  | succ n ih => exact (u _ ih).2.1

theorem return_remainder {x : Int} {P : Nat} (_hp : 0 < P)
    (h : atTime x P = x) (n : Nat) : atTime x n = atTime x (n % P) := by
  have many (k : Nat) : atTime x (P*k) = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,addTime,ih,h]
  have eq : P*(n/P)+n%P = n := by rw [Nat.add_comm,Nat.mod_add_div]
  calc
    atTime x n = atTime x (P*(n/P)+n%P) := congrArg (atTime x) eq.symm
    _ = _ := by rw [addTime,many]

theorem stays {x : Int} {P : Nat} (h : Closed x P) (n : Nat) :
    (atTime x n).natAbs ≤ 9464 := by
  rw [return_remainder h.1 h.2.1]
  exact (h.2.2 _ (Nat.mod_lt n h.1)).1

/-- Every trajectory that never exits the interval eventually hits an anchor.
No assertion is made about the continuation of a trajectory after an exit. -/
theorem reaches (x : Int) (inside : ∀ n, (atTime x n).natAbs ≤ 9464) :
    ∃ t, atTime x t ∈ centers := by
  suffices go : ∀ m : Nat, ∀ y : Int, y.natAbs ≤ m →
      (∀ n, (atTime y n).natAbs ≤ 9464) → ∃ t, atTime y t ∈ centers from
    go x.natAbs x (Nat.le_refl _) inside
  intro m
  induction m with
  | zero =>
    intro y hy _
    have : y = 0 := by omega
    subst y
    exact ⟨0,by decide⟩
  | succ m ih =>
    intro y hy bound
    rcases descent y (bound 0) with rep | ⟨t,_,_,halt⟩
    · exact ⟨0,rep⟩
    · have small := halt.resolve_right (Nat.not_lt.mpr (bound t))
      obtain ⟨s,hs⟩ := ih (atTime y t) (by omega) (fun n => by rw [← addTime]; exact bound _)
      exact ⟨t+s,by rw [addTime]; exact hs⟩

theorem center_row {x : Int} (h : x ∈ centers) : ∃ a ∈ table, x ∈ a.nodes := by
  rw [← census.1,List.mem_map] at h
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,(rows a ha).2.2.1⟩

theorem closed_listed {x : Int} {P : Nat} (h : Closed x P) :
    ∃ a ∈ table, x ∈ a.nodes := by
  obtain ⟨t,ht⟩ := reaches x (stays h)
  obtain ⟨a,ha,mem⟩ := center_row ht
  have le := Nat.le_mul_of_pos_left t h.1
  have z := listed_closed ha mem (P*t-t)
  rw [← addTime,Nat.add_sub_of_le le,return_remainder h.1 h.2.1,
    Nat.mul_mod_right] at z
  exact ⟨a,ha,z⟩

/-- Exact characterization of all positive closed walks, including several laps. -/
theorem closed_iff (x : Int) (P : Nat) :
    Closed x P ↔ 0 < P ∧ ∃ a ∈ table, x ∈ a.nodes ∧ a.len ∣ P := by
  constructor
  · intro h
    obtain ⟨a,ha,hx⟩ := closed_listed h
    have r := rows a ha
    obtain ⟨_,_,ret,first⟩ := r.2.2.2.2.2 x hx
    have eq := (return_remainder r.1 ret P).symm.trans h.2.1
    have z := first _ (List.mem_range.mpr (Nat.mod_lt P r.1)) eq
    exact ⟨h.1,a,ha,hx,Nat.dvd_of_mod_eq_zero z⟩
  · rintro ⟨hp,a,ha,hx,d⟩
    have r := rows a ha
    have u := r.2.2.2.2.2
    refine ⟨hp,?_,?_⟩
    · rw [return_remainder r.1 (u _ hx).2.2.1,Nat.mod_eq_zero_of_dvd d]
      rfl
    · intro j _
      exact ⟨(u _ (listed_closed ha hx j)).1,(u _ (listed_closed ha hx (j+1))).1,rfl⟩

theorem cyclic_iff (x : Int) : Cyclic x ↔ x ∈ vertices := by
  unfold Cyclic vertices
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨P,h⟩
    exact closed_listed h
  · rintro ⟨a,ha,hx⟩
    exact ⟨a.len,(closed_iff x _).mpr ⟨(rows a ha).1,a,ha,hx,Nat.dvd_refl _⟩⟩

theorem first_iff (x : Int) (P : Nat) :
    FirstReturn x P ↔ ∃ a ∈ table, x ∈ a.nodes ∧ P = a.len := by
  constructor
  · rintro ⟨h,first⟩
    obtain ⟨pos,a,ha,hx,d⟩ := (closed_iff x P).mp h
    have r := rows a ha
    refine ⟨a,ha,hx,?_⟩
    have le := Nat.le_of_dvd pos d
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt =>
      first a.len r.1 lt (r.2.2.2.2.2 x hx).2.2.1)) le
  · rintro ⟨a,ha,hx,rfl⟩
    have r := rows a ha
    refine ⟨(closed_iff _ _).mpr ⟨r.1,a,ha,hx,Nat.dvd_refl _⟩,?_⟩
    intro n hn hlt eq
    exact (Nat.ne_of_gt hn) ((r.2.2.2.2.2 x hx).2.2.2 n (List.mem_range.mpr hlt) eq)


theorem claim : statement := closed_iff

end Collatz.RamSignedBox
