import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeBaseChangeSpans
universe u

section

open AddMonoidAlgebra

noncomputable abbrev _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap {K K' : Type u} [Field K] [Field K'] {r : ℕ} (φ : K →+* K') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
  AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ofCoeff_mapRange_eq_laurentMap {K K' : Type u} [Field K] [Field K'] {r : ℕ} (φ : K →+* K') (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ f := by
  rw [← coeff_inj]
  ext m
  simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.image_laurentMap_eq {K K' : Type u} [Field K] [Field K'] {r : ℕ} (φ : K →+* K') (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' G = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ '' G := by
  exact Set.image_congr (fun f _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ofCoeff_mapRange_eq_laurentMap φ f)

section

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.map_mem_idealOfSet_image {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (Φ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (hΦ : ∀ x ∈ R, Φ x ∈ T) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : R) (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G) :
    (⟨Φ x, hΦ x x.2⟩ : T) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T (Φ '' G) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Ideal.subset_span ⟨(y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hy, rfl⟩
  | zero =>
    have e : (⟨Φ ((0 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ (0 : R).2⟩ : T) = 0 := Subtype.ext (by simp)
    rw [e]; exact Ideal.zero_mem _
  | add y z _ _ hy hz =>
    have e : (⟨Φ ((y + z : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ (y + z).2⟩ : T) =
        ⟨Φ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ y.2⟩ + ⟨Φ (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ z.2⟩ := Subtype.ext (by simp)
    rw [e]; exact Ideal.add_mem _ hy hz
  | smul a y _ hy =>
    have e : (⟨Φ ((a • y : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ (a • y).2⟩ : T) =
        ⟨Φ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ a.2⟩ * ⟨Φ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hΦ _ y.2⟩ := Subtype.ext (by simp)
    rw [e]; exact Ideal.mul_mem_left _ _ hy

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_of_weights {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hwt : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0) :
    ∀ x ∈ R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r := by
  intro x hx
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero hgr hwt hx]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_mem_ideal_span (C : Subalgebra A (FractionRing A)) (X : Set (FractionRing A)) (x : C)
    (hx : x ∈ Ideal.span {y : C | (y : FractionRing A) ∈ X}) : (x : FractionRing A) ∈ Submodule.span C X := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : ((a • y : C) : FractionRing A) = a • (y : FractionRing A) := rfl
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.map_mem_span_image {K' : Type u} [Field K'] {A₀ : Type u} [CommRing A₀] [Algebra A₀ K'] (C : Subalgebra A (FractionRing A))
    (S : Subalgebra A₀ K') (φ : FractionRing A →+* K') (hφ : ∀ c ∈ C, φ c ∈ S) (X : Set (FractionRing A))
    (x : FractionRing A) (hx : x ∈ Submodule.span C X) : φ x ∈ Submodule.span S (φ '' X) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : φ (a • y) = (⟨φ a, hφ a a.2⟩ : S) • φ y := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; rfl
    rw [e]; exact Submodule.smul_mem _ _ hy

variable {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ} {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_chart_of_mem_idealOfSet {A₀ : Type u} [CommRing A₀] [Algebra A₀ K'] (N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hZ' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N'.constants : Set (FractionRing A)))
    (hgr' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N'.chart)
    (hwt' : ∀ f ∈ N'.chart, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ≠ 0 →
      ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0)
    (G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hG' : G' ⊆ N'.chart) (col' : List (FractionRing A))
    (hcol' : Ideal.span {x : N'.constants | (x : FractionRing A) ∈ col'} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N'.chart G'))
    (φ' : FractionRing A →+* K') (Φ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (hΦ' : ∀ c, Φ' (single 0 c) = single 0 (φ' c)) (T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (S : Subalgebra A₀ K')
    (hTW : ∀ t ∈ T, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K' r) (hTS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) = (fun x => single 0 x) '' (S : Set K'))
    (hφS : ∀ c ∈ N'.constants, φ' c ∈ S) (t : T) (ht : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T (Φ' '' G')) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K' r t ∈ Submodule.span S (φ' '' {g | g ∈ col'}) := by
  induction ht using Submodule.span_induction with
  | mem y hy =>
    refine hy.elim fun g hg => ?_
    have hgR : g ∈ N'.chart := hG' hg.1
    have hgc : g = single 0 (g.coeff 0) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero hgr' hwt' hgR
    have hcC : g.coeff 0 ∈ N'.constants := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coeff_zero_mem_constants N' hZ' hgr' hwt' hgR
    have h1 : (⟨g, hgR⟩ : N'.chart) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N'.chart G' := Ideal.subset_span hg.1
    have h2 : (⟨g.coeff 0, hcC⟩ : N'.constants) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N'.chart G') := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantContraction_eq_comap N' hZ' hgr' hwt', Ideal.mem_comap]
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N' hZ' hgr' hwt' ⟨g.coeff 0, hcC⟩ = ⟨g, hgR⟩ := Subtype.ext hgc.symm
      rw [e]; exact h1
    rw [← hcol'] at h2
    have h2' : (⟨g.coeff 0, hcC⟩ : N'.constants) ∈
        Ideal.span {y : N'.constants | (y : FractionRing A) ∈ ({g | g ∈ col'} : Set (FractionRing A))} := h2
    have h3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.map_mem_span_image N'.constants S φ' hφS {g | g ∈ col'} _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_mem_ideal_span N'.constants {g | g ∈ col'} _ h2')
    rw [← hg.2, hgc, hΦ', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single]
    exact h3
  | zero => rw [ZeroMemClass.coe_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [AddMemClass.coe_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul a y _ hy =>
    have ha : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) := Algebra.mem_inf.mpr ⟨a.2, hTW _ a.2⟩
    rw [hTS] at ha
    refine ha.elim fun s hs => ?_
    have hse : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = single 0 s := hs.2.symm
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K' r ((a • y : T) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K' r (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := by
      rw [smul_eq_mul, MulMemClass.coe_mul, map_mul, hse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single]
    have h4 := Submodule.smul_mem _ (⟨s, hs.1⟩ : S) hy
    rw [e]; exact h4

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeBaseChangeSpans
