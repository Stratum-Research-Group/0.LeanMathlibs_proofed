import Desingularization.WeakFactorization.ChamberCharts.InvertedIndices
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {C : Chamber F}

def weightSlice (Ch : ToricChart k K) (Inv : Finset (Fin Ch.dim)) (d : ℤ) : Set (Fin Ch.dim → ℤ) :=
  {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = d}

theorem add_mem_weightSlice (Ch : ToricChart k K) {Inv : Finset (Fin Ch.dim)} {m : Fin Ch.dim → ℤ} (hm : m ∈ Ch.invertedCone Inv) {d : ℤ} :
    ∀ x ∈ weightSlice Ch Inv d, x + m ∈ weightSlice Ch Inv (d + Ch.weight m) := by
  intro x hx
  obtain ⟨hxc, hxw⟩ := hx
  show x + m ∈ Ch.invertedCone Inv ∧ Ch.weight (x + m) = d + Ch.weight m
  refine ⟨?_, ?_⟩
  · rw [ToricChart.invertedCone.eq_1] at hxc hm ⊢
    simp only [Set.mem_ofPred_eq] at hxc hm ⊢
    intro j hj hjI
    simp only [Pi.add_apply]
    exact add_nonneg (hxc j hj hjI) (hm j hj hjI)
  · simp only [ToricChart.weight.eq_1, map_add] at hxw ⊢
    omega

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0) {Ch : ToricChart k K}
variable (hadj : Wd.minus = C ∨ Wd.plus = C) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (hCh : Ch.IsChartAt F Wd R0)
include hadj hd hCh

omit hadj hd hCh in
private theorem isUnitIn_mul_aux {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {a b : M}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at ha hb ⊢
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

omit hadj hd hCh in
private theorem isUnitIn_inv_aux {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {a : M}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a⁻¹ := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at ha ⊢
  obtain ⟨ha1, ha2, ha3⟩ := ha
  exact ⟨ha3, inv_ne_zero ha2, by rw [inv_inv]; exact ha1⟩

omit hadj hd hCh in
private theorem isUnitIn_of_mul_aux {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {a b : M}
    (ha : a ∈ R) (hb : b ∈ R) (hab : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at hab ⊢
  obtain ⟨-, h2, h3⟩ := hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h2
  refine ⟨ha, left_ne_zero_of_mul h2, ?_⟩
  have he : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  rw [he]
  exact R.mul_mem hb h3

omit hadj hd hCh in
private theorem exists_mul_mem_of_mem_localizationAt_aux {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M}
    {p : Ideal A} (hp : p.IsPrime) {x : M} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ s : A, s ∉ p ∧ x * (s : M) ∈ A := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : M) ≠ 0 := by
        intro h
        apply hb
        have : b = 0 := Subtype.ext h
        rw [this]
        exact p.zero_mem
      rw [inv_mul_cancel₀ hb0]
      exact A.one_mem
  | algebraMap r => exact ⟨1, h1, by simpa using A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨s', hs', hys⟩ := hy
    refine ⟨s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    have he : (x + y) * ((s * s' : A) : M) = x * s * s' + y * s' * s := by push_cast; ring
    rw [he]
    exact A.add_mem (A.mul_mem hxs s'.2) (A.mul_mem hys s.2)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨s', hs', hys⟩ := hy
    refine ⟨s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    have he : (x * y) * ((s * s' : A) : M) = (x * s) * (y * s') := by push_cast; ring
    rw [he]
    exact A.mul_mem hxs hys

omit hadj hd hCh in
private theorem isUnitIn_localizationAt_aux {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M}
    {p : Ideal A} {s : A} (hs : s ∉ p) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) (s : M) := by
  have hs0 : (s : M) ≠ 0 := by
    intro h
    apply hs
    have : s = 0 := Subtype.ext h
    rw [this]
    exact p.zero_mem
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1, _root_.Desingularization.LogRegularModels.localizationAt.eq_1]
  exact ⟨Algebra.subset_adjoin (Or.inl s.2), hs0, Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩

omit hadj hd hCh in
private theorem mem_weightSlice_of_shift_aux {Ch : ToricChart k K} {Inv : Finset (Fin Ch.dim)} {m0 x : Fin Ch.dim → ℤ}
    {d e : ℤ} (hm0 : ∀ j : Fin Ch.dim, (j : ℕ) < Ch.numPolynomialCoords → j ∉ Inv → m0 j = 0)
    (hm0w : Ch.weight m0 = d) (hx : x ∈ Ch.exponentCone) (hxw : Ch.weight x = d + e) :
    x + -m0 ∈ weightSlice Ch Inv e := by
  show x + -m0 ∈ Ch.invertedCone Inv ∧ Ch.weight (x + -m0) = e
  refine ⟨?_, ?_⟩
  · rw [ToricChart.invertedCone.eq_1]
    rw [ToricChart.exponentCone.eq_1] at hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro j hj hjI
    simp only [Pi.add_apply, Pi.neg_apply, hm0 j hj hjI, neg_zero, add_zero]
    exact hx j hj
  · simp only [ToricChart.weight.eq_1, map_add, map_neg] at hm0w hxw ⊢
    omega

theorem exists_unit_mul_mem_span [Desingularization.PerfectBaseField k] {g : K} {l : ℤ} (hx : F.embedding g * F.gradingElement ^ l ∈ o.localAlgebra) :
    ∃ c, c ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (Ch.monomial '' weightSlice Ch (o.invertedIndices Ch) 0) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R1 c ∧
      c * g ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (Ch.monomial '' weightSlice Ch (o.invertedIndices Ch) l) := by
  classical
  have hR01 : R0 ≤ R1 := by
    have h := hd
    rw [_root_.Desingularization.LogRegularModels.Dominates.eq_1] at h
    exact h.1
  have hRwall : o.localAlgebra ∈ Wd.base := mem_wall_of_mem_chamber hadj o.localAlgebra_mem_chamber
  have hdeg : R0 ≤ F.degreeZero o.localAlgebra := by
    rw [o.contraction_localAlgebra]
    exact hR01
  have hRspec := o.mem_spec_wallChartAlgebra hRwall hdeg
  rw [_root_.Desingularization.LogRegularModels.spec.eq_1] at hRspec
  obtain ⟨p, hp, hReq⟩ := hRspec
  have hxR : F.embedding g * F.gradingElement ^ l ∈
      _root_.Desingularization.LogRegularModels.localizationAt o.wallChartAlgebra p := hReq ▸ hx
  obtain ⟨s, hs, hxs⟩ := exists_mul_mem_of_mem_localizationAt_aux hp hxR
  have hcov := Wd.cover
  rw [GradedExtension.IsCover.eq_1] at hcov
  have hinv : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant F.embedding F.gradingElement
      o.wallChartAlgebra :=
    Desingularization.WeakFactorization.WallCharts.invariant_of_graded_field F
      (hcov.2.1 _ o.wallChartAlgebra_mem_charts).2.1
  let M : ℤ → Submodule (F.degreeZero o.wallChartAlgebra) K := fun e =>
    { carrier := {γ | F.embedding γ * F.gradingElement ^ e ∈ o.wallChartAlgebra}
      add_mem' := fun {a b} ha hb => by
        have ha' : F.embedding a * F.gradingElement ^ e ∈ o.wallChartAlgebra := ha
        have hb' : F.embedding b * F.gradingElement ^ e ∈ o.wallChartAlgebra := hb
        show F.embedding (a + b) * F.gradingElement ^ e ∈ o.wallChartAlgebra
        rw [map_add, add_mul]
        exact o.wallChartAlgebra.add_mem ha' hb'
      zero_mem' := by
        show F.embedding 0 * F.gradingElement ^ e ∈ o.wallChartAlgebra
        rw [map_zero, zero_mul]
        exact o.wallChartAlgebra.zero_mem
      smul_mem' := fun r a ha => by
        have ha' : F.embedding a * F.gradingElement ^ e ∈ o.wallChartAlgebra := ha
        have hr : (r : K) ∈ Subalgebra.comap F.embedding o.wallChartAlgebra := r.2
        show F.embedding (r • a) * F.gradingElement ^ e ∈ o.wallChartAlgebra
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
        exact o.wallChartAlgebra.mul_mem ((Subalgebra.mem_comap _ _ _).1 hr) ha' }
  have hh : ∀ (e : ℤ) (γ : K), F.embedding γ * F.gradingElement ^ e ∈ o.wallChartAlgebra → γ ∈ M e :=
    fun e γ h => h
  obtain ⟨sb, σ, hσM, hσs, hsum⟩ := hasTermsIn_of_invariant (R0 := F.degreeZero o.wallChartAlgebra) (M := M) hinv hh s.2
  obtain ⟨sa, α, hαM, hαs, hasum⟩ := hasTermsIn_of_invariant (R0 := F.degreeZero o.wallChartAlgebra) (M := M) hinv hh hxs
  have hcoeff := coeff_mul_eq_of_eq_mul (F := F) (g := g) (l := l) rfl hαs hasum hσs hsum
  have hterm : ∀ e, F.embedding (σ e) * F.gradingElement ^ e ∈ o.wallChartAlgebra := fun e => hσM e
  obtain ⟨d, hdsb, hdp⟩ : ∃ d ∈ sb, (⟨_, hterm d⟩ : o.wallChartAlgebra) ∉ p := by
    by_contra hcon
    push Not at hcon
    apply hs
    have hseq : s = ∑ e ∈ sb, (⟨_, hterm e⟩ : o.wallChartAlgebra) := by
      apply Subtype.ext
      rw [hsum, AddSubmonoidClass.coe_finsetSum]
    rw [hseq]
    exact Ideal.sum_mem p hcon
  have hunitR : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra
      (F.embedding (σ d) * F.gradingElement ^ d) := by
    rw [hReq]
    exact isUnitIn_localizationAt_aux hdp
  have hch := hCh
  rw [ToricChart.IsChartAt.eq_1] at hch
  obtain ⟨-, hspan, -, -, -⟩ := hch
  rw [ToricChart.SpansWeightIdeals.eq_1] at hspan
  have hmemWI : ∀ (e : ℤ) (γ : K), F.embedding γ * F.gradingElement ^ e ∈ o.wallChartAlgebra →
      γ ∈ _root_.Desingularization.LogRegularModels.spanIn R0
        (Ch.monomial '' {m | m ∈ Ch.exponentCone ∧ Ch.weight m = e}) := by
    intro e γ hγ
    rw [← hspan e, weightIdeal.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1]
    exact Submodule.subset_span ⟨o.wallChartAlgebra, o.wallChartAlgebra_mem_charts, o.wallBase_mem_spec,
      Algebra.subset_adjoin (Or.inr hγ)⟩
  have hσspan := hmemWI d (σ d) (hterm d)
  have hαspan := hmemWI (d + l) (α (d + l)) (hαM (d + l))
  have hR0R : ∀ r ∈ R0, F.embedding r ∈ o.localAlgebra := fun r hr => o.embedding_mem (hR01 hr)
  obtain ⟨m0, ⟨hm0cone, hm0w⟩, hm0unit⟩ := exists_isUnitIn_gradedMonomial F Ch o.isLocalSubalgebra hR0R
    (X := {m | m ∈ Ch.exponentCone ∧ Ch.weight m = d})
    (fun m hm => _root_.Desingularization.WeakFactorization.ChamberCharts.gradedMonomial_mem_of_mem_cone hCh hRwall hdeg hm.1) (fun m hm => hm.2) hσspan hunitR
  have hsingle : ∀ j : Fin Ch.dim, (Pi.single j 1 : Fin Ch.dim → ℤ) ∈ Ch.exponentCone := by
    intro j
    rw [ToricChart.exponentCone.eq_1]
    simp only [Set.mem_ofPred_eq]
    intro i _
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Pi.single_apply, hij]
  have hm0inv : ∀ j : Fin Ch.dim, (j : ℕ) < Ch.numPolynomialCoords → j ∉ o.invertedIndices Ch → m0 j = 0 := by
    intro j hj hjInv
    have hcone := hm0cone
    rw [ToricChart.exponentCone.eq_1] at hcone
    simp only [Set.mem_ofPred_eq] at hcone
    have hnn : 0 ≤ m0 j := hcone j hj
    by_contra hne
    apply hjInv
    rw [OverPoint.invertedIndices.eq_1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj, ?_⟩
    have hrest : m0 - Pi.single j 1 ∈ Ch.exponentCone := by
      rw [ToricChart.exponentCone.eq_1]
      simp only [Set.mem_ofPred_eq]
      intro i hi
      by_cases hij : i = j
      · subst hij
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]
        exact hcone i hi
    have hmul : gradedMonomial F Ch m0 =
        gradedMonomial F Ch (Pi.single j 1) * gradedMonomial F Ch (m0 - Pi.single j 1) := by
      rw [← gradedMonomial_add]
      congr 1
      abel
    rw [hmul] at hm0unit
    exact isUnitIn_of_mul_aux (_root_.Desingularization.WeakFactorization.ChamberCharts.gradedMonomial_mem_of_mem_cone hCh hRwall hdeg (hsingle j))
      (_root_.Desingularization.WeakFactorization.ChamberCharts.gradedMonomial_mem_of_mem_cone hCh hRwall hdeg hrest) hm0unit
  refine ⟨σ d * Ch.monomial (-m0), ?_, ?_, ?_⟩
  · apply mul_monomial_mem_span Ch R0 _ hσspan
    rintro x ⟨hxc, hxw⟩
    exact mem_weightSlice_of_shift_aux hm0inv hm0w hxc (by rw [add_zero]; exact hxw)
  · apply o.isUnitIn_base_of_isUnitIn
    have hw : Ch.weight (-m0) = -d := by
      simp only [ToricChart.weight.eq_1, map_neg] at hm0w ⊢
      omega
    have ht : F.gradingElement ^ d ≠ 0 := zpow_ne_zero _ (parameter_ne_zero F)
    have hexp : F.embedding (σ d * Ch.monomial (-m0)) =
        (F.embedding (σ d) * F.gradingElement ^ d) * gradedMonomial F Ch (-m0) := by
      rw [gradedMonomial, hw, zpow_neg, map_mul]
      field_simp
    rw [hexp]
    refine isUnitIn_mul_aux hunitR ?_
    rw [gradedMonomial_neg]
    exact isUnitIn_inv_aux hm0unit
  · have hcg : σ d * Ch.monomial (-m0) * g = α (d + l) * Ch.monomial (-m0) := by
      rw [← hcoeff d hdsb]
      ring
    rw [hcg]
    apply mul_monomial_mem_span Ch R0 _ hαspan
    rintro x ⟨hxc, hxw⟩
    exact mem_weightSlice_of_shift_aux hm0inv hm0w hxc hxw

end OverPoint

end Desingularization.WeakFactorization.ChamberCharts
