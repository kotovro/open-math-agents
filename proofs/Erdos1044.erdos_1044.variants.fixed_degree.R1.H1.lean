import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1

-- Step Erdos1044.erdos_1044.variants.fixed_degree.R1.H1: hypothesis H1 of reduction Erdos1044.erdos_1044.variants.fixed_degree.R1
-- Credit: @kotovro
-- H1 := ∀ n : ℕ, 0 < n →   maxBoundaryLength (X ^ n - 1) ∈     {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
--
-- z^n - 1 is a product of n linear factors whose roots are the n-th roots of unity, so it is
-- admissible, and its degree is n. The primitivity of the root supplies the factorisation
-- X^n - 1 = ∏ i < n, (X - ζ^i); each ζ^i has norm one, hence |ζ^i| <= 1.

open Polynomial ENNReal Erdos1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H1 := by
  intro n hn
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  refine ⟨X ^ n - 1, ⟨n, hn, fun i => ζ ^ (i : ℕ), ?_, ?_⟩, ?_, rfl⟩
  · intro i
    have hζnorm : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn.ne').mp h1
    simp [norm_pow, hζnorm]
  · have hfac : (X ^ n - 1 : ℂ[X]) = ∏ i ∈ Finset.range n, (X - C (ζ ^ i)) := by
      have h := X_pow_sub_C_eq_prod (R := ℂ) hζ (α := (1 : ℂ)) (a := (1 : ℂ)) hn (one_pow n)
      simpa using h
    rw [hfac, Fin.prod_univ_eq_prod_range (fun i => X - C (ζ ^ i)) n]
  · simpa using natDegree_X_pow_sub_C (n := n) (1 : ℂ)