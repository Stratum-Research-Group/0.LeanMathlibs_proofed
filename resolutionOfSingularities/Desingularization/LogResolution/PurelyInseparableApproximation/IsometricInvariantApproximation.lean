import Desingularization.LogResolution.PurelyInseparableApproximation.SpectralNorm
open Polynomial IntermediateField
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K : Type u} [NormedField K]
  [CompleteSpace K] [Algebra K P]

lemma exists_isometric_algHom_adjoin_gen_eq (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (α : P) (hα : IsIntegral K α)
    (ρ : P) (hρ : aeval ρ (minpoly K α) = 0) :
    ∃ σ : K⟮α⟯ →ₐ[K] P, σ (AdjoinSimple.gen K α) = ρ ∧ ∀ z, ‖σ z‖ = ‖(z : P)‖ := by
  let pb := IntermediateField.adjoin.powerBasis hα
  have hgen : pb.gen = AdjoinSimple.gen K α := IntermediateField.adjoin.powerBasis_gen hα
  let σ := pb.lift ρ (by rw [hgen, IntermediateField.minpoly_gen]; exact hρ)
  refine ⟨σ, by rw [← hgen]; exact pb.lift_gen _ _, ?_⟩
  by_cases hnt : ∃ c : K, 1 < ‖c‖
  · let _ : NontriviallyNormedField K := { (inferInstance : NormedField K) with non_trivial := hnt }
    have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun a b => by
        rw [← hK, ← hK, ← hK, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
    exact norm_adjoinSimple_algHom_apply_eq hK α hα σ
  · push Not at hnt
    have hK1 : ∀ c : K, ‖algebraMap K P c‖ ≤ 1 := fun c => (hK c).trans_le (hnt c)
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
    have hzI : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    have hz' : (z : P) ≠ 0 := by simpa using hz
    have hσz : σ z ≠ 0 := by simpa using hz
    rw [norm_eq_one_of_isIntegral_of_ne_zero hK1 _ (hzI.map σ) hσz,
      norm_eq_one_of_isIntegral_of_ne_zero hK1 (z : P) (hzI.map (K⟮α⟯.val)) hz']

lemma norm_multiset_prod_map_congr (s : Multiset P) (u v : P → P) (h : ∀ a ∈ s, ‖u a‖ = ‖v a‖) :
    ‖(s.map u).prod‖ = ‖(s.map v).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    rw [h a (Multiset.mem_cons_self _ _), ih fun b hb => h b (Multiset.mem_cons_of_mem hb)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {K : Type u} [NormedField K] [CompleteSpace K] [Algebra K P]

theorem exists_near_mem_purelyInseparableClosure_of_isIsometric_invariant (hU : FiberSystems.IsometryExtends.{u}) (hmaxi : FiberSystems.IsMaximalValuedField P)
    (hsmall : #K < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hunc : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (x : P)
    (hx : ∀ g : P ≃+* P, FiberSystems.IsIsometric g → (∀ c : K, g (algebraMap K P c) = algebraMap K P c) → g x = x)
    (r' : ℝ) (hr' : 0 < r') : ∃ t ∈ purelyInseparableClosure p (algebraMap K P).fieldRange, ‖x - t‖ ≤ r' := by
  haveI := hmaxi.ac
  set r := r' / 2 with hrdef
  have hr : 0 < r := by positivity
  have ext : ∀ (M : IntermediateField K P), #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) → ∀ σ : M →ₐ[K] P,
      (∀ z, ‖σ z‖ = ‖(z : P)‖) → ∃ g : P ≃+* P, FiberSystems.IsIsometric g ∧
        (∀ c : K, g (algebraMap K P c) = algebraMap K P c) ∧ ∀ z : M, g z = σ z := by
    intro M hM σ hσ
    obtain ⟨g, hg, hgz⟩ := hU P hmaxi M.toSubfield σ.toRingHom hσ (Or.inl ⟨hunc, hM⟩)
    refine ⟨g, hg, fun c => ?_, hgz⟩
    have := hgz ⟨algebraMap K P c, M.algebraMap_mem c⟩
    rw [this]
    exact σ.commutes c
  have card : ∀ y : P, #K⟮y⟯ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    intro y
    refine (cardinalMk_adjoin_le K {y}).trans_lt ?_
    have h1 : #({y} : Set P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
      rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans hunc
    exact max_lt (max_lt hsmall h1) hunc
  by_cases hA : ∃ α : P, IsIntegral K α ∧ ‖x - α‖ < r
  · obtain ⟨α, hα, hxα⟩ := hA
    set f := (minpoly K α).map (algebraMap K P) with hf
    have hroot : ∀ ρ ∈ f.roots, ‖α - ρ‖ ≤ r := by
      intro ρ hρ
      have hρ' : aeval ρ (minpoly K α) = 0 := by
        have := isRoot_of_mem_roots hρ; rwa [IsRoot, hf, eval_map_algebraMap] at this
      obtain ⟨σ, hσgen, hσ⟩ := exists_isometric_algHom_adjoin_gen_eq hK α hα ρ hρ'
      obtain ⟨g, hg, hgK, hgz⟩ := ext K⟮α⟯ (card α) σ hσ
      have hgx := hx g hg hgK
      have hgα : g α = ρ := by have := hgz (AdjoinSimple.gen K α); rwa [hσgen] at this
      have e : α - ρ = (α - x) + g (x - α) := by rw [map_sub, hgx, hgα]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_sub_rev]; exact hxα.le
      · rw [hg (x - α)]; exact hxα.le
    have hfK : ∀ n, f.coeff n ∈ (algebraMap K P).fieldRange := fun n => by
      rw [hf, coeff_map]; exact ⟨_, rfl⟩
    obtain ⟨t, ht, hαt⟩ := exists_near_mem_purelyInseparableClosure_of_roots_near (p := p) (r' := r') _ f ((minpoly.monic hα).map _)
      (by rw [hf, natDegree_map]; exact minpoly.natDegree_pos hα) hfK α hr.le
      (by rw [hrdef]; linarith) hroot
    refine ⟨t, ht, ?_⟩
    have e : x - t = (x - α) + (α - t) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by linarith) hαt)
  · push Not at hA
    exfalso
    obtain ⟨δ, hδ⟩ := hmaxi.onto (r / 2) (by positivity)
    have hδ0 : δ ≠ 0 := by intro h; rw [h, norm_zero] at hδ; linarith
    have htr : Transcendental K x := fun h => by
      have := hA x h.isIntegral; simp at this; linarith
    have htr2 : Transcendental K (x + δ) := fun h => by
      have := hA _ h.isIntegral
      rw [show x - (x + δ) = -δ by ring, norm_neg, hδ] at this; linarith
    have hpoly : ∀ h : K[X], ‖aeval (x + δ) h‖ = ‖aeval x h‖ := by
      intro h
      by_cases h0 : h = 0
      · simp [h0]
      set hP := h.map (algebraMap K P) with hhP
      have hsplit : C hP.leadingCoeff * (hP.roots.map fun a => X - C a).prod = hP :=
        C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
      have hev : ∀ y : P, aeval y h = hP.leadingCoeff * (hP.roots.map fun a => y - a).prod := by
        intro y
        rw [← eval_map_algebraMap, ← hhP]
        conv_lhs => rw [← hsplit]
        rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        congr 2
        apply Multiset.map_congr rfl
        intro a _; simp
      rw [hev, hev, norm_mul, norm_mul]
      congr 1
      apply norm_multiset_prod_map_congr
      intro a ha
      have hint : IsIntegral K a := by
        have hr0 := isRoot_of_mem_roots ha
        rw [IsRoot, hhP, eval_map_algebraMap] at hr0
        exact (IsAlgebraic.isIntegral ⟨h, h0, hr0⟩)
      have hxa := hA a hint
      rw [show x + δ - a = (x - a) + δ by ring]
      exact norm_add_eq_left_of_lt (by rw [hδ]; linarith)
    let e1 := RatFunc.algEquivOfTranscendental x htr
    let e2 := RatFunc.algEquivOfTranscendental (x + δ) htr2
    let σ : K⟮x⟯ →ₐ[K] P := (K⟮x + δ⟯.val).comp (e2.toAlgHom.comp e1.symm.toAlgHom)
    have hσ : ∀ z, ‖σ z‖ = ‖(z : P)‖ := by
      intro z
      obtain ⟨u, rfl⟩ := e1.surjective z
      have h1 := RatFunc.algEquivOfTranscendental_apply x htr u
      have h2 := RatFunc.algEquivOfTranscendental_apply (x + δ) htr2 u
      have h3 : σ (e1 u) = ((e2 u : K⟮x + δ⟯) : P) := by simp [σ]
      rw [h3, h2, h1, norm_div, norm_div, hpoly, hpoly]
    have hσx : σ (AdjoinSimple.gen K x) = x + δ := by
      simp [σ, e1, e2]
    obtain ⟨g, hg, hgK, hgz⟩ := ext K⟮x⟯ (card x) σ hσ
    have hgx := hx g hg hgK
    have := hgz (AdjoinSimple.gen K x)
    rw [hσx] at this
    have h4 : g x = x + δ := this
    rw [hgx] at h4
    exact hδ0 (by linear_combination -h4)

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
