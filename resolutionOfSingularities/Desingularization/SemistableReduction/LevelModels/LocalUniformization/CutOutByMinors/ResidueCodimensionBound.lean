import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WordsRestrictAlongResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueImageGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ComapResidue
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K')

theorem valuation_boundaryConstant_lt_one {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : vk F.ϖ < 1 := by
  have h : ((vk F.ϖ : NNReal) : ℝ) < 1 := by
    rw [F.nrm]
    calc Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
      _ = 1 := Real.exp_zero
  exact_mod_cast h

theorem boundaryConstant_ne_zero {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : F.ϖ ≠ 0 := by
  intro h0
  have hnrm := F.nrm
  rw [h0, map_zero, NNReal.coe_zero] at hnrm
  exact (Real.exp_pos (-1)).ne hnrm

theorem algebraMap_mem_of_isUnitIn {S : Subalgebra vk.integer K} {p : k} (hp : vk p < 1) (hu : IsUnitIn S (algebraMap k K p)) (c : k) :
    algebraMap k K c ∈ S := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact S.zero_mem
  have hvc : vk c ≠ 0 := (Valuation.ne_zero_iff vk).2 hc
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (zero_lt_iff.2 hvc)) hp
  have hle : vk (c * p ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    have hn' := hn.le
    calc vk c * vk p ^ n ≤ vk c * (vk c)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hvc
  have h1 : algebraMap k K (c * p ^ n) ∈ S := by
    have := S.algebraMap_mem (⟨c * p ^ n, hle⟩ : vk.integer)
    rw [ExistsResidueFrame.algebraMap_integer_eq] at this; exact this
  have e : algebraMap k K c = algebraMap k K (c * p ^ n) * ((algebraMap k K p)⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hu.2.1), mul_one]
  rw [e]; exact S.mul_mem h1 (S.pow_mem hu.2.2 n)

theorem exists_isUnitIn_of_one_mem_span (w' : SeminormPoint vk K') {T : Set K'} (hT : T ⊆ w'.R) (h1 : (1 : K') ∈ span w'.R T) : ∃ t ∈ T, IsUnitIn w'.R t := by
  by_contra hno
  push_neg at hno
  have key : ∀ x ∈ span w'.R T, x ∈ w'.R ∧ w'.v x = 0 := by
    intro x hx
    unfold span at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hT hx, (w'.supp x (hT hx)).2 (hno x hx)⟩
    | zero => exact ⟨w'.R.zero_mem, (w'.supp 0 w'.R.zero_mem).2 fun h => h.2.1 rfl⟩
    | add x y _ _ a b =>
      exact ⟨w'.R.add_mem a.1 b.1, le_antisymm ((w'.add x a.1 y b.1).trans (by rw [a.2, b.2, max_self])) (w'.nonneg _)⟩
    | smul r x _ a =>
      refine ⟨w'.R.mul_mem r.2 a.1, ?_⟩
      show w'.v ((r : K') * x) = 0
      rw [w'.mul _ r.2 _ a.1, a.2, mul_zero]
  have h := (key 1 h1).2
  rw [w'.one] at h; exact one_ne_zero h

def comapResidueFun {S : Subalgebra vk.integer K} (hSξ : S ≤ ξ) (w' : SeminormPoint vk K') : K → ℝ := fun x =>
  open Classical in if h : x ∈ S then w'.v (ρ ⟨x, hSξ h⟩) else 0

theorem comapResidueFun_of_mem {S : Subalgebra vk.integer K} (hSξ : S ≤ ξ) (w' : SeminormPoint vk K') {x : K} (hx : x ∈ S) :
    comapResidueFun ρ hSξ w' x = w'.v (ρ ⟨x, hSξ hx⟩) := dif_pos hx

def comapResidue (hres : IsResidueMap ξ ρ) {S : Subalgebra vk.integer K} (hSξ : S ≤ ξ) (hloc : IsLocalSubalgebra S)
    (hk : ∀ c : k, algebraMap k K c ∈ S) (w' : SeminormPoint vk K') (hdom : Dominates w'.R (residueImage ρ S)) : SeminormPoint vk K where
  R := S
  v := comapResidueFun ρ hSξ w'
  junk x hx := dif_neg hx
  nonneg x := by
    by_cases h : x ∈ S
    · rw [comapResidueFun_of_mem ρ hSξ w' h]; exact w'.nonneg _
    · have h0 : comapResidueFun ρ hSξ w' x = 0 := dif_neg h
      rw [h0]
  one := by
    rw [comapResidueFun_of_mem ρ hSξ w' S.one_mem]
    have e : ρ ⟨1, hSξ S.one_mem⟩ = 1 := map_one ρ
    rw [e]; exact w'.one
  mul x hx y hy := by
    rw [comapResidueFun_of_mem ρ hSξ w' hx, comapResidueFun_of_mem ρ hSξ w' hy, comapResidueFun_of_mem ρ hSξ w' (S.mul_mem hx hy)]
    have e : ρ ⟨x * y, hSξ (S.mul_mem hx hy)⟩ = ρ ⟨x, hSξ hx⟩ * ρ ⟨y, hSξ hy⟩ := by
      rw [← map_mul]; exact congrArg ρ (Subtype.ext rfl)
    rw [e]; exact w'.mul _ (hdom.1 (mem_residueImage ρ hSξ hx)) _ (hdom.1 (mem_residueImage ρ hSξ hy))
  add x hx y hy := by
    rw [comapResidueFun_of_mem ρ hSξ w' hx, comapResidueFun_of_mem ρ hSξ w' hy, comapResidueFun_of_mem ρ hSξ w' (S.add_mem hx hy)]
    have e : ρ ⟨x + y, hSξ (S.add_mem hx hy)⟩ = ρ ⟨x, hSξ hx⟩ + ρ ⟨y, hSξ hy⟩ := by
      rw [← map_add]; exact congrArg ρ (Subtype.ext rfl)
    rw [e]; exact w'.add _ (hdom.1 (mem_residueImage ρ hSξ hx)) _ (hdom.1 (mem_residueImage ρ hSξ hy))
  triv := by
    rcases w'.triv with h | h
    · left; intro c
      rw [comapResidueFun_of_mem ρ hSξ w' (hk c)]
      exact (congrArg w'.v (ExistsResidueFrame.apply_algebraMap_of_isResidueMap hres c)).trans (h c)
    · right; intro c hc
      rw [comapResidueFun_of_mem ρ hSξ w' (hk c)]
      exact (congrArg w'.v (ExistsResidueFrame.apply_algebraMap_of_isResidueMap hres c)).trans (h c hc)
  supp x hx := by
    rw [comapResidueFun_of_mem ρ hSξ w' hx, w'.supp _ (hdom.1 (mem_residueImage ρ hSξ hx))]
    exact not_congr ⟨isUnitIn_of_dominates_residueImage ρ hres hSξ hloc hdom hx, fun hu => isUnitIn_of_residueImage_le ρ hdom.1 (isUnitIn_residueImage ρ hres hSξ hu)⟩

section
variable {σ σ' : Type}

theorem coeff_mapRenameCoeffs (e : σ ≃ σ') (P : MvPowerSeries σ K) (d : σ →₀ ℕ) (hd : coeff d P ∈ ξ) :
    coeff (Finsupp.equivMapDomain e d) (mapRenameCoeffs ξ ρ e.toEmbedding P) = ρ ⟨coeff d P, hd⟩ := by
  rw [← embDomain_eq_equivMapDomain]
  unfold mapRenameCoeffs
  rw [coeff_embDomain_rename, coeff_map, coeff_liftToSubalgebra ξ _ d hd]
  rfl

theorem mapRenameCoeffs_pow (e : σ ↪ σ') {P : MvPowerSeries σ K} (hP : HasCoeffsIn (ξ : Set K) P) (n : ℕ) :
    mapRenameCoeffs ξ ρ e (P ^ n) = mapRenameCoeffs ξ ρ e P ^ n := by
  unfold mapRenameCoeffs; rw [liftToSubalgebra_pow ξ hP, map_pow, map_pow]

theorem mapRenameCoeffs_prod (e : σ ↪ σ') {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (ξ : Set K) (F i)) :
    mapRenameCoeffs ξ ρ e (∏ i ∈ s, F i) = ∏ i ∈ s, mapRenameCoeffs ξ ρ e (F i) := by
  unfold mapRenameCoeffs; rw [liftToSubalgebra_prod ξ s F hF, map_prod, map_prod]

theorem mapRenameCoeffs_sum (e : σ ↪ σ') {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (ξ : Set K) (F i)) :
    mapRenameCoeffs ξ ρ e (∑ i ∈ s, F i) = ∑ i ∈ s, mapRenameCoeffs ξ ρ e (F i) := by
  unfold mapRenameCoeffs; rw [liftToSubalgebra_sum ξ s F hF, RingHom.map_finsetSum, map_sum (MvPowerSeries.rename (R := K') e)]

theorem mapRenameCoeffs_sum_mul_prod_pow {r : ℕ} (e : σ ↪ σ') (q : MvPolynomial (Fin r) K) (D : ℕ) (F G : Fin r → MvPowerSeries σ K)
    (hq : ∀ α, q.coeff α ∈ ξ) (hF : ∀ i, HasCoeffsIn (ξ : Set K) (F i)) (hG : ∀ i, HasCoeffsIn (ξ : Set K) (G i)) :
    mapRenameCoeffs ξ ρ e (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) =
      ∑ α ∈ q.support, C (ρ ⟨q.coeff α, hq α⟩) * ∏ i, mapRenameCoeffs ξ ρ e (F i) ^ α i * mapRenameCoeffs ξ ρ e (G i) ^ (D - α i) := by
  have hfac : ∀ (α : Fin r →₀ ℕ) i, HasCoeffsIn (ξ : Set K) (F i ^ α i * G i ^ (D - α i)) := fun α i =>
    HomogeneousIndependence.hasCoeffsIn_mul ξ (HomogeneousIndependence.hasCoeffsIn_pow ξ (hF i) _) (HomogeneousIndependence.hasCoeffsIn_pow ξ (hG i) _)
  have hpr : ∀ α : Fin r →₀ ℕ, HasCoeffsIn (ξ : Set K) (∏ i, F i ^ α i * G i ^ (D - α i)) := fun α =>
    HomogeneousIndependence.hasCoeffsIn_prod ξ _ _ fun i _ => hfac α i
  rw [mapRenameCoeffs_sum ρ e _ _ fun α _ => HomogeneousIndependence.hasCoeffsIn_mul ξ (HomogeneousIndependence.hasCoeffsIn_C ξ (hq α)) (hpr α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mapRenameCoeffs_mul ξ ρ e (HomogeneousIndependence.hasCoeffsIn_C ξ (hq α)) (hpr α), mapRenameCoeffs_C ξ ρ e (hq α), mapRenameCoeffs_prod ρ e _ _ fun i _ => hfac α i]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mapRenameCoeffs_mul ξ ρ e (HomogeneousIndependence.hasCoeffsIn_pow ξ (hF i) _) (HomogeneousIndependence.hasCoeffsIn_pow ξ (hG i) _), mapRenameCoeffs_pow ρ e (hF i), mapRenameCoeffs_pow ρ e (hG i)]

variable (hres : IsResidueMap ξ ρ) {S : Subalgebra vk.integer K} (hSξ : S ≤ ξ) (hloc : IsLocalSubalgebra S)
  (hk : ∀ c : k, algebraMap k K c ∈ S) (w' : SeminormPoint vk K') (hdom : Dominates w'.R (residueImage ρ S))

theorem gaussNorm_mapRenameCoeffs (e : σ ≃ σ') {P : MvPowerSeries σ K} (hP : HasCoeffsIn (S : Set K) P) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w' (mapRenameCoeffs ξ ρ e.toEmbedding P) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm (comapResidue ρ hres hSξ hloc hk w' hdom) P := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  refine (Equiv.iSup_congr (Finsupp.equivCongrLeft e) fun d => ?_).symm
  show w'.v (coeff (Finsupp.equivMapDomain e d) (mapRenameCoeffs ξ ρ e.toEmbedding P)) = comapResidueFun ρ hSξ w' (coeff d P)
  rw [coeff_mapRenameCoeffs ρ e P d (hSξ (hP d)), comapResidueFun_of_mem ρ hSξ w' (hP d)]

theorem leadingCoeffsAlgIndependent_of_comapResidue (hwR : w'.R = residueImage ρ S) (e : σ ≃ σ') {r : ℕ} {F G : Fin r → MvPowerSeries σ K}
    {F' G' : Fin r → MvPowerSeries σ' K'} (hF : ∀ i, HasCoeffsIn (S : Set K) (F i)) (hG : ∀ i, HasCoeffsIn (S : Set K) (G i))
    (hF' : ∀ i, mapRenameCoeffs ξ ρ e.toEmbedding (F i) = F' i) (hG' : ∀ i, mapRenameCoeffs ξ ρ e.toEmbedding (G i) = G' i)
    (h : LeadingCoeffsAlgIndependent (comapResidue ρ hres hSξ hloc hk w' hdom) F G) : LeadingCoeffsAlgIndependent w' F' G' := by
  classical
  intro D q' hq' hone hdeg
  obtain ⟨α₀, hα₀⟩ := hone
  have hl : ∀ α, ∃ s : ξ, (s : K) ∈ S ∧ ρ s = q'.coeff α := fun α => exists_mem_of_mem_residueImage ρ (hwR ▸ (hq' α).1)
  choose s hsS hsρ using hl
  let q : MvPolynomial (Fin r) K := ∑ α ∈ q'.support, MvPolynomial.monomial α (s α : K)
  have hqc : ∀ α, q.coeff α = if α ∈ q'.support then (s α : K) else 0 := by
    intro α
    show MvPolynomial.coeff α (∑ β ∈ q'.support, MvPolynomial.monomial β (s β : K)) = _
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' q'.support α fun β => (s β : K)]
  have hs0 : ∀ α ∈ q'.support, (s α : K) ≠ 0 := by
    intro α hα h0
    have e0 : s α = 0 := Subtype.ext h0
    have := hsρ α
    rw [e0, map_zero] at this
    exact (MvPolynomial.mem_support_iff.1 hα) this.symm
  have hsupp : q.support = q'.support := by
    ext α
    rw [MvPolynomial.mem_support_iff, hqc]
    by_cases hα : α ∈ q'.support
    · rw [if_pos hα]; exact ⟨fun _ => hα, fun _ => hs0 α hα⟩
    · rw [if_neg hα]; exact ⟨fun h => absurd rfl h, fun h => absurd h hα⟩
  have hqS : ∀ α, q.coeff α ∈ S := by
    intro α; rw [hqc]
    by_cases hα : α ∈ q'.support
    · rw [if_pos hα]; exact hsS α
    · rw [if_neg hα]; exact S.zero_mem
  have hρq : ∀ α, ρ ⟨q.coeff α, hSξ (hqS α)⟩ = q'.coeff α := by
    intro α
    by_cases hα : α ∈ q'.support
    · have e1 : (⟨q.coeff α, hSξ (hqS α)⟩ : ξ) = s α := Subtype.ext ((hqc α).trans (if_pos hα))
      rw [e1, hsρ]
    · have e1 : (⟨q.coeff α, hSξ (hqS α)⟩ : ξ) = 0 := Subtype.ext ((hqc α).trans (if_neg hα))
      rw [e1, map_zero]; exact (MvPolynomial.notMem_support_iff.1 hα).symm
  have hv : ∀ α, (comapResidue ρ hres hSξ hloc hk w' hdom).v (q.coeff α) = w'.v (q'.coeff α) := by
    intro α
    show comapResidueFun ρ hSξ w' (q.coeff α) = _
    rw [comapResidueFun_of_mem ρ hSξ w' (hqS α), hρq]
  have h1 := h D q (fun α => ⟨hqS α, by rw [hv]; exact (hq' α).2⟩) ⟨α₀, by rw [hv]; exact hα₀⟩
    (fun i => by
      rw [MvPolynomial.degreeOf_le_iff, hsupp]
      exact MvPolynomial.degreeOf_le_iff.1 (hdeg i))
  have hco : HasCoeffsIn (S : Set K) (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) :=
    HomogeneousIndependence.hasCoeffsIn_sum S _ _ fun α _ => HomogeneousIndependence.hasCoeffsIn_mul S (HomogeneousIndependence.hasCoeffsIn_C S (hqS α))
      (HomogeneousIndependence.hasCoeffsIn_prod S _ _ fun i _ => HomogeneousIndependence.hasCoeffsIn_mul S (HomogeneousIndependence.hasCoeffsIn_pow S (hF i) _) (HomogeneousIndependence.hasCoeffsIn_pow S (hG i) _))
  rw [← gaussNorm_mapRenameCoeffs ρ hres hSξ hloc hk w' hdom e hco,
    mapRenameCoeffs_sum_mul_prod_pow ρ e.toEmbedding q D F G (fun α => hSξ (hqS α)) (fun i d => hSξ (hF i d)) (fun i d => hSξ (hG i d)), hsupp] at h1
  rw [← h1]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hρq α]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [hF' i, hG' i]

end

theorem residue_ne_zero_and_mem_radical (hres : IsResidueMap ξ ρ) {z ξ₁ : Subalgebra vk.integer K} {ξ₁' : Subalgebra vk.integer K'} (hzξ : z ≤ ξ)
    (hloc : IsLocalizationOf z ξ₁) (hle : residueImage ρ z ≤ ξ₁') (hun : ∀ b (hb : b ∈ z), IsUnitIn ξ₁ b → IsUnitIn ξ₁' (ρ ⟨b, hzξ hb⟩))
    {p p' : k} (hp : p ≠ 0) (hpp : vk p' = vk p) (hp1 : vk p' ≤ 1) {n : K} (hn : n ∈ z)
    (hrad : algebraMap k K p ∈ radical ξ₁ {n}) :
    ρ ⟨n, hzξ hn⟩ ≠ 0 ∧ algebraMap k K' p' ∈ radical ξ₁' {ρ ⟨n, hzξ hn⟩} := by
  obtain ⟨-, N, hN⟩ := hrad
  obtain ⟨g, hg, hgN⟩ := mem_span_singleton.1 hN
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 g hg
  have e1 : b * algebraMap k K p ^ N = a * n := by
    calc b * algebraMap k K p ^ N = b * (a * b⁻¹ * n) := by rw [hgN, div_eq_mul_inv]
      _ = (b * b⁻¹) * (a * n) := by ring
      _ = a * n := by rw [mul_inv_cancel₀ hbu.2.1, one_mul]
  have e2 : ρ ⟨b, hzξ hb⟩ * algebraMap k K' p ^ N = ρ ⟨a, hzξ ha⟩ * ρ ⟨n, hzξ hn⟩ := by
    rw [← ExistsResidueFrame.apply_algebraMap_of_isResidueMap hres p, ← map_pow, ← map_mul, ← map_mul]
    exact congrArg ρ (Subtype.ext (by push_cast; exact e1))
  have hbu' := hun b hb hbu
  have hp' : algebraMap k K' p ≠ 0 := (map_ne_zero (algebraMap k K')).2 hp
  have hvp : vk p ≠ 0 := (Valuation.ne_zero_iff vk).2 hp
  have hmem : ∀ c : k, vk c ≤ 1 → algebraMap k K' c ∈ ξ₁' := fun c hc => by
    have := ξ₁'.algebraMap_mem (⟨c, hc⟩ : vk.integer)
    rw [ExistsResidueFrame.algebraMap_integer_eq] at this; exact this
  refine ⟨fun h0 => ?_, hmem p' hp1, N, ?_⟩
  · rw [h0, mul_zero] at e2
    exact mul_ne_zero hbu'.2.1 (pow_ne_zero N hp') e2
  · have hU : algebraMap k K' p' = algebraMap k K' (p' / p) * algebraMap k K' p := by
      rw [← map_mul, div_mul_cancel₀ _ hp]
    have hUm : algebraMap k K' (p' / p) ∈ ξ₁' := hmem _ (by rw [map_div₀, hpp, div_self hvp])
    have e3 : algebraMap k K' p ^ N = (ρ ⟨b, hzξ hb⟩)⁻¹ * (ρ ⟨a, hzξ ha⟩ * ρ ⟨n, hzξ hn⟩) := by
      rw [← e2, inv_mul_cancel_left₀ hbu'.2.1]
    refine mem_span_singleton.2 ⟨algebraMap k K' (p' / p) ^ N * (ρ ⟨b, hzξ hb⟩)⁻¹ * ρ ⟨a, hzξ ha⟩,
      ξ₁'.mul_mem (ξ₁'.mul_mem (ξ₁'.pow_mem hUm N) hbu'.2.2) (hle (mem_residueImage ρ hzξ ha)), ?_⟩
    rw [hU, mul_pow, e3]; ring

end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimBoundOfResidue (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk) (hC : ChainProperties vk) (hSA : CoeffSpanProperties vk) (hGam : GaussPointProperties vk)
    (hExistsUniqueGaussPoint : ExistsUniqueGaussPoint vk) (hRB : NormalizedClosureRestrictionProperties vk) (hCB : CutConsequencesOfHorizontal vk) : CodimBoundOfResidue vk := by
  intro A K' _ _ F' c' ξ ρ φ r c m hRes hpp hφ hCut h1 hcod w' hw'
  have hWR : WordsRestrictAlongResidue vk := wordsRestrictAlongResidue vk
  obtain ⟨hw'R, hw'π, z', hz', hw'z'⟩ := id hw'
  have hres := hRes.res
  obtain ⟨-, -, hRB3, hRB4, hRB5, -⟩ := hRB A.F.X ξ ρ A.F.var hRes.mem hres
  have hz'X : z' ∈ restrictedSpace A.F.X ρ := hRes.X_eq ▸ hz'
  obtain ⟨z, hbel, -⟩ := id hz'X
  have hz : z ∈ A.F.X := hbel.1
  have hzξ : z ≤ ξ := hbel.2.1
  have hzz' : residueImage ρ z ≤ z' := hbel.2.2.1
  obtain ⟨O, hO, hzO, hOX⟩ := hV.pt A.F.var hz
  have hOz : IsLocalizationOf O z := (hB.spec_iff.mp hzO).2
  obtain ⟨-, -, hNiff, -⟩ := hRB4 O hO hOX (hOz.1.trans hzξ)
  have hz'N : z' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)) := (hNiff z').2 ⟨hz'X, z, hzO, hbel⟩
  have hNX : spec (GlobalPrincipalization.normalization (residueImage ρ O)) ⊆ F'.X := fun R hR => hRes.X_eq ▸ ((hNiff R).1 hR).1
  have hw'N : w'.R ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)) :=
    hV.chart_mem F'.var hNX hw'R ((hB.spec_iff.mp hz'N).2.1.trans hw'z'.1)
  obtain ⟨hw'X, S, hSO, hbelS⟩ := (hNiff w'.R).1 hw'N
  have hS : S ∈ A.F.X := hbelS.1
  have hSξ : S ≤ ξ := hbelS.2.1
  have hdom : Dominates w'.R (residueImage ρ S) := hbelS.2.2
  have hSloc : IsLocalSubalgebra S := isLocalSubalgebra_of_mem hB hV A.F.var hS
  have hzloc : IsLocalSubalgebra z := isLocalSubalgebra_of_mem hB hV A.F.var hz
  have hzS : z ≤ S := le_of_residueImage_le_of_dominates ρ hres hOz (hB.spec_iff.mp hSO).2.1 hSξ hSloc hzξ hzz' hw'z'.1 hdom
  have hϖ'S : algebraMap k A.K F'.ϖ ∈ S := by
    have := S.algebraMap_mem (⟨F'.ϖ, (valuation_boundaryConstant_lt_one F').le⟩ : vk.integer)
    rw [ExistsResidueFrame.algebraMap_integer_eq] at this; exact this
  have hϖ'0 : algebraMap k K' F'.ϖ ≠ 0 := (map_ne_zero (algebraMap k K')).2 (boundaryConstant_ne_zero F')
  have hU' : IsUnitIn w'.R (ρ ⟨algebraMap k A.K F'.ϖ, hSξ hϖ'S⟩) := by
    have e : ρ ⟨algebraMap k A.K F'.ϖ, hSξ hϖ'S⟩ = algebraMap k K' F'.ϖ := ExistsResidueFrame.apply_algebraMap_of_isResidueMap hres F'.ϖ
    have h1' : (1 : K') ∈ span w'.R {algebraMap k K' F'.ϖ} := (F'.const w'.R hw'R) ▸ hw'π
    obtain ⟨a, ha, hae⟩ := mem_span_singleton.1 h1'
    refine ⟨hdom.1 (mem_residueImage ρ hSξ hϖ'S), by rw [e]; exact hϖ'0, ?_⟩
    rw [e, ← eq_inv_of_mul_eq_one_left hae.symm]; exact ha
  have hkS : ∀ c : k, algebraMap k A.K c ∈ S :=
    algebraMap_mem_of_isUnitIn (valuation_boundaryConstant_lt_one F') (isUnitIn_of_dominates_residueImage ρ hres hSξ hSloc hdom hϖ'S hU')
  have h1πS : (1 : A.K) ∈ A.F.π S := by
    rw [A.F.const S hS]
    exact mem_span_singleton.2 ⟨algebraMap k A.K A.F.ϖ⁻¹, hkS _, by rw [← map_mul, inv_mul_cancel₀ (boundaryConstant_ne_zero A.F), map_one]⟩
  have hφS : φ S ⊆ S := idealSheaf_apply_subset hB hV A.F.var hφ hS
  have h1φS : (1 : A.K) ∈ φ S := by
    have h2 : (1 : K') ∈ span w'.R (residueImageSet ρ (φ S)) := by
      rw [← hRB5 φ w'.R S (hP.loc w') hbelS, ← hRes.π_eq w'.R hw'R]; exact hw'π
    obtain ⟨t, ⟨f, hfφ, rfl⟩, htu⟩ := exists_isUnitIn_of_one_mem_span w'
      (by rintro _ ⟨f, hf, rfl⟩; exact hdom.1 (mem_residueImage ρ hSξ (hφS hf))) h2
    exact one_mem_of_isUnitIn hV A.F.var hφ hS hfφ (isUnitIn_of_dominates_residueImage ρ hres hSξ hSloc hdom (hφS hfφ) htu)
  obtain ⟨htrK, -, hnorm, -⟩ := hCB A.F.π ξ S ρ r c (isEssentiallyFiniteType_of_mem hV A.F.var hS)
    ((hV.gen A.F.var hS).2 ⟨hRes.mem, hSξ⟩) hres (hCut S hS hSξ h1φS) h1πS
  have hwR : w'.R = residueImage ρ S := ((hRB3 S hS hSξ).2.2.2.1 hnorm w'.R).1 ⟨hw'X, hbelS⟩
  have hwz : (comapResidue ρ hres hSξ hSloc hkS w' hdom).HasCenter z := by
    refine ⟨hzS, fun f hf => ?_⟩
    obtain ⟨h3, h4⟩ := hw'z'.2 (ρ ⟨f, hzξ hf⟩) (hzz' (mem_residueImage ρ hzξ hf))
    have hv : (comapResidue ρ hres hSξ hSloc hkS w' hdom).v f = w'.v (ρ ⟨f, hzξ hf⟩) := comapResidueFun_of_mem ρ hSξ w' (hzS hf)
    rw [hv]
    exact ⟨h3, h4.trans (not_congr ⟨isUnitIn_of_dominates_residueImage ρ hres hzξ hzloc hbel.2.2 hf,
      fun hu => isUnitIn_of_residueImage_le ρ hzz' (isUnitIn_residueImage ρ hres hzξ hu)⟩)⟩
  have hw : comapResidue ρ hres hSξ hSloc hkS w' hdom ∈ A.F.tube A.F.X :=
    show S ∈ A.F.X ∧ (1 : A.K) ∈ A.F.π S ∧ ∃ R ∈ A.F.X, (comapResidue ρ hres hSξ hSloc hkS w' hdom).HasCenter R from
      ⟨hS, h1πS, z, hz, hwz⟩
  obtain ⟨R, hR, hwRc, l, hl, η, hη, ξ₁, hξ₁, hηξ₁, t, n, d, a, b, htr, hnd, hLc⟩ := hcod _ hw
  have hRz : R = z := hP.cen_uniq A.F.var hR hz hwRc hwz
  rw [hRz] at hl hnd
  obtain ⟨l', hl', e, he⟩ := hWR A K' F' c' ξ ρ φ hRes z' hz' z hbel l hl
  obtain ⟨⟨η', hη', -⟩, hall⟩ := hExistsUniqueGaussPoint K' A.j F' F'.X F'.X c' (hM.self F').1 (isOpenSubspace_self F') F'.inv w' hw'
  obtain ⟨⟨-, -, ξ₁', hξ₁', hη'ξ₁'⟩, -, -⟩ := hall η' hη'
  obtain ⟨hf', hGen'⟩ := hGam.gen0 c' (hM.self F').1 (isOpenSubspace_self F') F'.inv w' hw' η' hη' z' hz' ξ₁' hξ₁' hw'z' hη'ξ₁' l' hl'
  obtain ⟨hf, hGen⟩ := hGam.gen0 A.c (hM.self A.F).1 (isOpenSubspace_self A.F) A.F.inv _ hw η hη z hz ξ₁ hξ₁ hwz hηξ₁ l hl
  have hkeep : MapsCoeffsInto (expansionOfList l).τ (z : Set A.K) := mapsCoeffsInto_expansionOfList hC hSA A.c hz hl
  have hword : ∀ y (hy : y ∈ z), mapRenameCoeffs ξ ρ e.toEmbedding ((expansionOfList l).τ y) = (expansionOfList l').τ (ρ ⟨y, hzξ hy⟩) := fun y hy =>
    mapRenameCoeffs_apply_of_coeff_eq ξ ρ e (expansionOfList l).τ (expansionOfList l').τ ⟨y, hzξ hy⟩ (he ⟨y, hzξ hy⟩)
  have key : ∀ f (hfz : f ∈ z), η'.v (ρ ⟨f, hzξ hfz⟩) = η.v f := by
    intro f hfz
    rw [hf' _ (hzz' (mem_residueImage ρ hzξ hfz)), hf f hfz, ← hword f hfz]
    exact gaussNorm_mapRenameCoeffs ρ hres hSξ hSloc hkS w' hdom e fun d => hzS (hkeep f hfz d)
  have hz'ξ₁' : z' ≤ ξ₁' := (hB.spec_iff.mp hGen'.1).2.1
  have hun : ∀ x (hx : x ∈ z), IsUnitIn ξ₁ x → IsUnitIn ξ₁' (ρ ⟨x, hzξ hx⟩) := by
    intro x hx hxu
    have h5 : η.v x = 1 := by
      obtain ⟨hle, hiff⟩ := hηξ₁.2 x hxu.1
      exact le_antisymm hle (not_lt.1 fun hlt => (hiff.1 hlt) hxu)
    obtain ⟨-, hiff'⟩ := hη'ξ₁'.2 _ (hz'ξ₁' (hzz' (mem_residueImage ρ hzξ hx)))
    by_contra hnu
    have h6 := hiff'.2 hnu
    rw [key x hx, h5] at h6
    exact lt_irrefl _ h6
  have hmono : ∀ x (hx : x ∈ z), x ∈ monomials (pullback A.F.X A.F.π) ξ₁ → ρ ⟨x, hzξ hx⟩ ∈ monomials (pullback F'.X F'.π) ξ₁' := by
    intro x hx hxm
    have hπm : algebraMap k A.K A.F.ϖ ∈ A.F.π ξ₁ := by
      rw [A.F.const ξ₁ hξ₁]; exact Submodule.subset_span rfl
    have hpm : algebraMap k A.K A.F.ϖ ∈ pullback A.F.X A.F.π ξ₁ :=
      Submodule.subset_span ⟨ξ₁, hξ₁, ⟨le_refl _, subset_refl _⟩, hπm⟩
    obtain ⟨h0, hr⟩ := residue_ne_zero_and_mem_radical ρ hres hzξ (hB.spec_iff.mp hGen.1).2 (hzz'.trans hz'ξ₁') hun (boundaryConstant_ne_zero A.F)
      (NNReal.coe_injective (F'.nrm.trans A.F.nrm.symm)) (valuation_boundaryConstant_lt_one F').le hx (hxm.2.2 hpm)
    exact mem_monomials_pullback_of_span_eq_singleton hV F'.var hξ₁' (isLocalSubalgebra_of_mem hB hV F'.var hξ₁') (F'.const ξ₁' hξ₁')
      (hz'ξ₁' (hzz' (mem_residueImage ρ hzξ hx))) h0 hr
  have hser : ∀ (x y : A.K) (hx : IsUnitIn S x) (hy : y ∈ z), HasCoeffsIn (S : Set A.K) (C x⁻¹ * (expansionOfList l).τ y) ∧
      mapRenameCoeffs ξ ρ e.toEmbedding (C x⁻¹ * (expansionOfList l).τ y) = C (ρ ⟨x, hSξ hx.1⟩)⁻¹ * (expansionOfList l').τ (ρ ⟨y, hzξ hy⟩) := by
    intro x y hx hy
    have hxξ : IsUnitIn ξ x := ⟨hSξ hx.1, hx.2.1, hSξ hx.2.2⟩
    refine ⟨HomogeneousIndependence.hasCoeffsIn_mul S (HomogeneousIndependence.hasCoeffsIn_C S hx.2.2) fun d => hzS (hkeep y hy d), ?_⟩
    rw [mapRenameCoeffs_mul ξ ρ _ (HomogeneousIndependence.hasCoeffsIn_C ξ hxξ.2.2) fun d => hzξ (hkeep y hy d), mapRenameCoeffs_C ξ ρ _ hxξ.2.2, hword y hy, map_inv_of_isUnitIn ρ hxξ]
  have hlv : ∀ x (hx : x ∈ S), w'.v (ρ ⟨x, hSξ hx⟩) = (comapResidue ρ hres hSξ hSloc hkS w' hdom).v x := fun x hx =>
    (comapResidueFun_of_mem ρ hSξ w' hx).symm
  unfold PresentationChain.CodimLE
  refine ⟨z', hz', hw'z', l', hl', η', hη', ξ₁', hξ₁', hη'ξ₁', t, fun i => ρ ⟨n i, hzξ (hnd i).1⟩,
    fun i => ρ ⟨d i, hzξ (hnd i).2.1⟩, fun i => ρ ⟨a i, hSξ (hnd i).2.2.2.2.1.1⟩,
    fun i => ρ ⟨b i, hSξ (hnd i).2.2.2.2.2.1.1⟩, ?_, fun i => ?_, ?_⟩
  · exact le_trans (by rw [htrK]; exact self_le_add_left _ _) htr
  · obtain ⟨hn, hd, hnm, hdm, hau, hbu, hav, hbv⟩ := hnd i
    exact ⟨hzz' (mem_residueImage ρ hzξ hn), hzz' (mem_residueImage ρ hzξ hd), hmono _ hn hnm, hmono _ hd hdm,
      isUnitIn_of_residueImage_le ρ hdom.1 (isUnitIn_residueImage ρ hres hSξ hau), isUnitIn_of_residueImage_le ρ hdom.1 (isUnitIn_residueImage ρ hres hSξ hbu),
      by rw [key _ hn, ← hav]; exact hlv _ hau.1, by rw [key _ hd, ← hbv]; exact hlv _ hbu.1⟩
  · exact leadingCoeffsAlgIndependent_of_comapResidue ρ hres hSξ hSloc hkS w' hdom hwR e
      (fun i => (hser (a i) (n i) (hnd i).2.2.2.2.1 (hnd i).1).1) (fun i => (hser (b i) (d i) (hnd i).2.2.2.2.2.1 (hnd i).2.1).1)
      (fun i => (hser (a i) (n i) (hnd i).2.2.2.2.1 (hnd i).1).2) (fun i => (hser (b i) (d i) (hnd i).2.2.2.2.2.1 (hnd i).2.1).2) hLc

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ComapResidue
