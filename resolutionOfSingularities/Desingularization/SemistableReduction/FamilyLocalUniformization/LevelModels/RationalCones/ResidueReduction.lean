import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelCoordinates
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def residueRep (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (x : g.Eb) : kk := by
  classical exact if h : x ≠ 0 ∧ g.vE x ≤ 1 then (g.res x h.2).choose else 0

theorem residueRep_zero (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep g 0 = 0 := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep]

theorem valuation_sub_residueRep_lt_one (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {x : g.Eb} (hx : g.vE x ≤ 1) : g.vE (x - algebraMap kk g.Eb (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep g x)) < 1 := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep
  split_ifs with h
  · exact (g.res x h.2).choose_spec
  · have hx0 : x = 0 := by
      by_contra h0
      exact h ⟨h0, hx⟩
    subst hx0
    simp

noncomputable def reduceMvPolynomial {σ : Type} (q : MvPolynomial σ g.Eb) : MvPolynomial σ kk :=
  ∑ m ∈ q.support, MvPolynomial.monomial m (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep g (q.coeff m))

theorem coeff_reduceMvPolynomial {σ : Type} (q : MvPolynomial σ g.Eb) (m : σ →₀ ℕ) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q).coeff m = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep g (q.coeff m) := by
  classical
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueRep_zero]

theorem valuation_coeff_sub_reduceMvPolynomial_lt_one {σ : Type} (q : MvPolynomial σ g.Eb) (hq : ∀ m, g.vE (q.coeff m) ≤ 1) :
    ∀ m, g.vE ((q - MvPolynomial.map (algebraMap kk g.Eb) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q)).coeff m) < 1 := by
  intro m
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coeff_reduceMvPolynomial]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_sub_residueRep_lt_one g (hq m)

theorem reduceMvPolynomial_ne_zero {σ : Type} (q : MvPolynomial σ g.Eb) (hq : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE q) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := hq.2
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_sub_residueRep_lt_one g (hq.1 m)
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coeff_reduceMvPolynomial, h0, MvPolynomial.coeff_zero_apply, map_zero, sub_zero, hm] at this
  exact lt_irrefl _ this

theorem mem_of_isResidueTranscendenceBasis (R : Subalgebra g.vE.integer K) {d : ℕ} (W : Fin d → K) (hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis R W) (i : Fin d) :
    W i ∈ R := by
  have hP : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE (MvPolynomial.X i : MvPolynomial (Fin d) g.Eb) := by
    refine ⟨fun m => ?_, ⟨Finsupp.single i 1, by simp⟩⟩
    rw [MvPolynomial.coeff_X]
    split_ifs <;> simp
  have := (hR.1 _ hP).1
  simpa using this

theorem exists_aeval_mem_nonUnits_of_isResidueTranscendenceBasis (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {d : ℕ} (W : Fin d → K) (Ws : Fin d → L.formField)
    (hWs : ∀ i, L.incl (Ws i) = W i) (hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis R W) :
    ∀ f ∈ L.comapSubalgebra R, ∃ q : MvPolynomial (Option (Fin d)) kk, q ≠ 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o f Ws) q ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  intro f hf
  obtain ⟨q, hq, hqv⟩ := hR.2 (L.incl f) hf
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial_ne_zero q hq, ?_⟩
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_aeval]
  have e : (fun i => L.incl (Option.elim i f Ws)) = fun o => Option.elim o (L.incl f) W := by
    funext o
    cases o <;> simp [hWs]
  rw [e]
  have hX : ∀ i, (fun o => Option.elim o (L.incl f) W) i ∈ R := by
    intro i
    cases i with
    | none => exact hf
    | some j => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_isResidueTranscendenceBasis R W hR j
  have hsm := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_mem_nonunitsIn_of_valuation_coeff_lt_one R hV hI _ hX _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_coeff_sub_reduceMvPolynomial_lt_one q hq.1)
  rw [map_sub] at hsm
  obtain ⟨M, hM⟩ := hI
  have h1 : MvPolynomial.aeval (fun o => Option.elim o (L.incl f) W) q ∈ M := by
    rw [← SetLike.mem_coe, hM]
    exact hqv
  have h2 := M.sub_mem h1 (by rw [← SetLike.mem_coe, hM]; exact hsm)
  rw [sub_sub_cancel] at h2
  rw [← hM]
  exact h2

theorem isResidueTranscendenceBasis_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {d : ℕ} (W : Fin d → K) (Ws : Fin d → L.formField)
    (hWs : ∀ i, L.incl (Ws i) = W i) (hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis R W) : Desingularization.LogRegularModels.IsResidueTranscendenceBasis (L.comapSubalgebra R) Ws :=
  ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_aeval_of_isResidueTranscendenceBasis L R W Ws hWs hR, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_aeval_mem_nonUnits_of_isResidueTranscendenceBasis L R hV hI W Ws hWs hR⟩

theorem aeval_sub_reduceMvPolynomial_mem_nonunitsIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {σ : Type} (X : σ → K) (Xs : σ → L.formField)
    (hXs : ∀ i, L.incl (Xs i) = X i) (hX : ∀ i, X i ∈ R) (q : MvPolynomial σ g.Eb) (hq : ∀ m, g.vE (q.coeff m) ≤ 1) :
    MvPolynomial.aeval X q - L.incl (MvPolynomial.aeval Xs (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_aeval, funext hXs, ← map_sub]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_mem_nonunitsIn_of_valuation_coeff_lt_one R hV hI X hX _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_coeff_sub_reduceMvPolynomial_lt_one q hq)

theorem aeval_pderiv_sub_reduceMvPolynomial_mem_nonunitsIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {σ : Type} (X : σ → K) (Xs : σ → L.formField)
    (hXs : ∀ i, L.incl (Xs i) = X i) (hX : ∀ i, X i ∈ R) (q : MvPolynomial σ g.Eb) (hq : ∀ m, g.vE (q.coeff m) ≤ 1)
    (j : σ) :
    MvPolynomial.aeval X (MvPolynomial.pderiv j q) -
      L.incl (MvPolynomial.aeval Xs (MvPolynomial.pderiv j (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q))) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_aeval, funext hXs, ← MvPolynomial.pderiv_map, ← map_sub, ← map_sub]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_mem_nonunitsIn_of_valuation_coeff_lt_one R hV hI X hX _ fun m => ?_
  rw [MvPolynomial.coeff_pderiv]
  have hn : ((m j : g.Eb) + 1) = algebraMap kk g.Eb ((m j : kk) + 1) := by simp
  rw [map_mul, hn]
  calc _ ≤ g.vE ((q - MvPolynomial.map (algebraMap kk g.Eb) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q)).coeff (m + Finsupp.single j 1)) * 1 := by
        gcongr
        exact g.valuation_algebraMap_le_one _
    _ < 1 := by
        rw [mul_one]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_coeff_sub_reduceMvPolynomial_lt_one q hq _

theorem exists_aeval_mem_nonUnits_isUnitIn_pderiv (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {d : ℕ} (W : Fin d → K) (Ws : Fin d → L.formField)
    (hWs : ∀ i, L.incl (Ws i) = W i) (hWR : ∀ i, W i ∈ R)
    (hsep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) g.Eb, (∀ n, g.vE (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) :
    ∀ f ∈ L.comapSubalgebra R, ∃ q : MvPolynomial (Option (Fin d)) kk,
      MvPolynomial.aeval (fun o => Option.elim o f Ws) q ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) ∧
      Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) (MvPolynomial.aeval (fun o => Option.elim o f Ws) (MvPolynomial.pderiv none q)) := by
  intro f hf
  obtain ⟨q, hq1, hqv, hqd⟩ := hsep (L.incl f) hf
  have hXs : ∀ o, L.incl (Option.elim o f Ws) = Option.elim o (L.incl f) W := by
    intro o
    cases o <;> simp [hWs]
  have hX : ∀ o, Option.elim o (L.incl f) W ∈ R := by
    intro o
    cases o with
    | none => exact hf
    | some j => exact hWR j
  have d1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_sub_reduceMvPolynomial_mem_nonunitsIn L R hV hI _ _ hXs hX q hq1
  have d2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_pderiv_sub_reduceMvPolynomial_mem_nonunitsIn L R hV hI _ _ hXs hX q hq1 none
  obtain ⟨M, hM⟩ := hI
  have mem : ∀ x, x ∈ M ↔ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun x => by rw [← hM]; rfl
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn L R ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L R ?_⟩
  · rw [← mem] at hqv d1 ⊢
    have := M.sub_mem hqv d1
    rwa [sub_sub_cancel] at this
  · set u := MvPolynomial.aeval (fun o => Option.elim o (L.incl f) W) (MvPolynomial.pderiv none q)
    set w := L.incl (MvPolynomial.aeval (fun o => Option.elim o f Ws) (MvPolynomial.pderiv none (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial q)))
    have hwR : w ∈ R := by
      have h1 : u - w ∈ R := d2.1
      have : w = u - (u - w) := by ring
      rw [this]
      exact R.sub_mem hqd.1 h1
    by_contra hw
    have hwN : w ∈ M := (mem w).mpr ⟨hwR, hw⟩
    have hd : u - w ∈ M := (mem _).mpr d2
    have hu : u ∈ M := by
      have := M.add_mem hd hwN
      rwa [sub_add_cancel] at this
    exact ((mem u).mp hu).2 hqd

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
