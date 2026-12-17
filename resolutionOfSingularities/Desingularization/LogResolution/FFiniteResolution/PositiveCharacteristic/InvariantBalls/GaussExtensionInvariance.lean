import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem radiusPow_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  unfold radiusPow Finsupp.prod
  simp

theorem radiusPow_pos {ι : Type} {c : ι → ℝ} (hc : ∀ a, 0 < c a) (d : ι →₀ ℕ) : 0 < radiusPow c d := by
  unfold radiusPow Finsupp.prod
  exact Finset.prod_pos fun a _ => pow_pos (hc a) _

theorem isConstantCoeffSection_of_constantCoeff_eq (hB : PowerSeriesHomExtensionLaws k) {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) (τ' : PowerSeriesHom k K' σ)
    (h1 : ∀ f, constantCoeff (τ' (i f)) = i f) (h2 : ∀ a, constantCoeff (τ' (v a)) = v a) : IsConstantCoeffSection τ' := by
  let φ : K' →ₐ[k] K' :=
    { (constantCoeff : MvPowerSeries σ K' →+* K').comp τ'.toRingHom with
      commutes' := fun r => by
        show constantCoeff (τ' (algebraMap k K' r)) = algebraMap k K' r
        rw [← i.commutes r]
        exact h1 _ }
  have hext := hB.hom_ext (Set.range i ∪ Set.range v) φ (AlgHom.id k K') hV.2 (by
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 f
    · exact h2 a)
  intro f
  exact congrArg (fun g : K' →ₐ[k] K' => g f) hext

section
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}

theorem isBoundedOnPolydisc_zero {σ : Type} (w : SeminormPoint k K') (ρ : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ K') t :=
  ⟨fun d => by rw [map_zero]; exact w.R.zero_mem, fun d => by rw [map_zero, toFun_zero, zero_mul]; exact ht⟩

theorem isBoundedOnPolydisc_pow (hGaussBoundRules : GaussBoundRules k) {σ : Type} {w : SeminormPoint k K'} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {F : MvPowerSeries σ K'}
    {t : ℝ} (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero =>
    have h0 := (hGaussBoundRules.const hρ).1 1 w.R.one_mem
    rw [map_one, w.one] at h0
    rw [pow_zero, pow_zero]
    exact h0
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact hGaussBoundRules.mul hρ ih hF

theorem isBoundedOnPolydisc_prod (hGaussBoundRules : GaussBoundRules k) {σ α : Type} {w : SeminormPoint k K'} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (s : Finset α) (F : α → MvPowerSeries σ K') (t : α → ℝ) (h : ∀ a ∈ s, IsBoundedOnPolydisc w ρ (F a) (t a)) :
    IsBoundedOnPolydisc w ρ (∏ a ∈ s, F a) (∏ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := (hGaussBoundRules.const hρ).1 1 w.R.one_mem
    rw [map_one, w.one] at h0
    rw [Finset.prod_empty, Finset.prod_empty]
    exact h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hGaussBoundRules.mul hρ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isBoundedOnPolydisc_of_mem_adjoin (hGaussBoundRules : GaussBoundRules k) {σ : Type} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hG : IsGaussExtension i v c η η') (τ' : PowerSeriesHom k K' σ)
    (h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc η' ρ (τ' (i f)) (η.v f)) (h2 : ∀ a, IsBoundedOnPolydisc η' ρ (τ' (v a)) (c a)) :
    ∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), IsBoundedOnPolydisc η' ρ (τ' x) (η'.v x) := by
  intro x hx
  obtain ⟨P, hP, rfl, -, hval⟩ := exists_eval₂_eq_and_toFun_eq_gaussNorm hG hx
  rw [hval, MvPolynomial.eval₂_eq, map_sum]
  have hsum : ∀ s : Finset (ι →₀ ℕ), IsBoundedOnPolydisc η' ρ (∑ d ∈ s,
      τ' ((i : K →+* K') (P.coeff d) * ∏ a ∈ d.support, v a ^ d a)) (gaussNorm c η P) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isBoundedOnPolydisc_zero η' ρ (gaussNorm_nonneg c η P)
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      refine (hGaussBoundRules.add hρ ?_ ih).1
      rw [map_mul, map_prod]
      have hp : IsBoundedOnPolydisc η' ρ (∏ a ∈ d.support, τ' (v a ^ d a)) (∏ a ∈ d.support, c a ^ d a) :=
        isBoundedOnPolydisc_prod hGaussBoundRules hρ _ _ _ fun a _ => by rw [map_pow]; exact isBoundedOnPolydisc_pow hGaussBoundRules hρ (h2 a) _
      have hm := hGaussBoundRules.mul hρ (h1 _ (hP d)) hp
      refine hGaussBoundRules.mono hm (fun s => ⟨hρ s, le_rfl⟩) ?_
      exact le_gaussNorm c η P d
  exact hsum _

theorem support_eq_top_iff_and_isUnitIn_vars (hV : IsPureTranscendentalBy i v) (hG : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a) :
    (η'.R = ⊤ ↔ η.R = ⊤) ∧ ∀ a, IsUnitIn η'.R (v a) := by
  have hva : ∀ a, v a ∈ η'.R := fun a => hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun a => isUnitIn_of_toFun_ne_zero η' (hva a) (by rw [hG.2.2.1 a]; exact (hc a).ne')⟩
  · exact eq_top_iff.2 fun x _ => by rw [hG.1.1, Subalgebra.mem_comap, h]; trivial
  · rw [eq_top_iff]
    intro x _
    obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_eval₂_div_eval₂ i v hV x
    have hP : CoeffsIn η.R P := fun d => by rw [h]; trivial
    have hQ' : CoeffsIn η.R Q := fun d => by rw [h]; trivial
    obtain ⟨d, hd⟩ : ∃ d, Q.coeff d ≠ 0 := MvPolynomial.ne_zero_iff.mp hQ
    have hu0 : IsUnitIn η.R (Q.coeff d) := ⟨hQ' d, hd, by rw [h]; trivial⟩
    have hpos0 : 0 < η.v (Q.coeff d) := lt_of_le_of_ne (η.nonneg _) (Ne.symm (toFun_ne_zero_of_isUnitIn η hu0))
    have hpos : η'.v (MvPolynomial.eval₂ (i : K →+* K') v Q) ≠ 0 := by
      rw [(toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hQ').2]
      exact ne_of_gt (lt_of_lt_of_le (mul_pos hpos0 (radiusPow_pos hc d)) (le_gaussNorm c η Q d))
    have hu := isUnitIn_of_toFun_ne_zero η' (toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hQ').1 hpos
    rw [div_eq_mul_inv]
    exact η'.R.mul_mem (toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hP).1 hu.2.2

theorem isInvariantUnderPolydisc_iff_of_isExtensionFixing (hGaussBoundRules : GaussBoundRules k) (hB : PowerSeriesHomExtensionLaws k) {σ : Type} (hV : IsPureTranscendentalBy i v) (hG : IsGaussExtension i v c η η')
    (τ : PowerSeriesHom k K σ) (τ' : PowerSeriesHom k K' σ) {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hτ : IsConstantCoeffSection τ) (hE : IsExtensionFixing i v τ τ') :
    IsInvariantUnderPolydisc η' ρ τ' ↔ IsInvariantUnderPolydisc η ρ τ := by
  have hif : ∀ f, f ∈ η.R ↔ i f ∈ η'.R := fun f => by rw [hG.1.1]; rfl
  have hv : ∀ f, η.v f = η'.v (i f) := hG.1.2
  have hva : ∀ a, v a ∈ η'.R := fun a => hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  constructor
  · intro hF f hf
    have hb := hF (i f) ((hif f).1 hf)
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have h := hb.1 d
      rw [hE.1] at h
      exact (hif _).2 h
    · have h := hb.2 d
      rw [hE.1] at h
      simp only [← hv] at h
      exact h
  · intro hF
    have hmv : IsConstantCoeffSection τ' := isConstantCoeffSection_of_constantCoeff_eq hB hV τ' (fun f => by
        rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, hτ f])
      (fun a => by rw [hE.2 a, constantCoeff_C])
    refine hGaussBoundRules.frac τ' hρ hmv hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hGaussBoundRules hρ hG τ' ?_ ?_)
    · intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hE.1]
        exact (hif _).1 ((hF f hf).1 d)
      · rw [hE.1]
        simp only [← hv]
        exact (hF f hf).2 d
    · intro a
      rw [hE.2 a, ← hG.2.2.1 a]
      exact (hGaussBoundRules.const hρ).1 _ (hva a)

theorem isInvariantUnderUnitPolydisc_of_isGaussExtension (hGaussBoundRules : GaussBoundRules k) (hB : PowerSeriesHomExtensionLaws k) {σ : Type} (hV : IsPureTranscendentalBy i v) (hG : IsGaussExtension i v c η η')
    (τ' : PowerSeriesHom k K' σ) (h1 : ∀ f, τ' (i f) = C (i f)) (h2 : ∀ a, IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') τ' (v a)) :
    IsInvariantUnderUnitPolydisc η' τ' := by
  have hρ : ∀ s : σ, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) s := fun _ => zero_le_one
  have hif : ∀ f, f ∈ η.R ↔ i f ∈ η'.R := fun f => by rw [hG.1.1]; rfl
  have hva : ∀ a, v a ∈ η'.R := fun a => hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hmv : IsConstantCoeffSection τ' := isConstantCoeffSection_of_constantCoeff_eq hB hV τ' (fun f => by rw [h1, constantCoeff_C])
    (fun a => by
      obtain ⟨u, -, hu0, he⟩ := h2 a
      rw [he, map_mul, hu0, mul_one, constantCoeff_C])
  refine hGaussBoundRules.frac τ' hρ hmv hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hGaussBoundRules hρ hG τ' ?_ ?_)
  · intro f hf
    rw [h1, hG.1.2 f]
    exact (hGaussBoundRules.const hρ).1 _ ((hif f).1 hf)
  · intro a
    obtain ⟨u, hu, hu0, he⟩ := h2 a
    rw [he]
    have hb1 : IsBoundedOnPolydisc η' (fun _ : σ => (1 : ℝ)) (C (v a) : MvPowerSeries σ K') (c a) := by
      rw [← hG.2.2.1 a]
      exact (hGaussBoundRules.const hρ).1 _ (hva a)
    have hb2 : IsBoundedOnPolydisc η' (fun _ : σ => (1 : ℝ)) u 1 :=
      ⟨fun d => (mem_support_and_toFun_le_one_of_mem_bot η' (mem_of_mem_primeSubfield_bot ⊥ (hu d))).1,
        fun d => by rw [radiusPow_one, mul_one]; exact (mem_support_and_toFun_le_one_of_mem_bot η' (mem_of_mem_primeSubfield_bot ⊥ (hu d))).2⟩
    have hm := hGaussBoundRules.mul hρ hb1 hb2
    rwa [mul_one] at hm

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
