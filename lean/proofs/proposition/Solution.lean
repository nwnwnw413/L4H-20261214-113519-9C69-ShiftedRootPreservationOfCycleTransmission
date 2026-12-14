import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro p n F u a root gone different _ _ hn _
  let C := SimpleGraph.cycleGraph n
  let deleted := deleteVertices C {gone}
  let stays : {j : Fin n // j ∉ ({gone} : Finset (Fin n))} :=
    ⟨root, by simpa using different⟩
  let before : ℤ := ∑ j : Fin n, ((F.dist u a + C.dist root j : ℕ) : ℤ)
  let after : ℤ := ∑ j : {j : Fin n // j ∉ ({gone} : Finset (Fin n))},
    ((F.dist u a + deleted.dist stays j : ℕ) : ℤ)
  let sn : ℤ := ∑ j : Fin n, (C.dist root j : ℤ)
  let snew : ℤ := ∑ j : {j : Fin n // j ∉ ({gone} : Finset (Fin n))},
    (deleted.dist stays j : ℤ)
  change after = before ↔ snew - sn = (F.dist u a : ℤ)
  let d : ℤ := (F.dist u a : ℤ)
  have hbefore : before = (n : ℤ) * d + sn := by
    simp [before, sn, d, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const]
  have hafter : after = ((n - 1 : ℕ) : ℤ) * d + snew := by
    simp [after, snew, d, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hafter, hbefore, hcast]
  dsimp [d]
  constructor <;> intro h <;> nlinarith
