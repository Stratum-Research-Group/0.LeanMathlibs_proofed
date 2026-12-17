import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.IntegralityAndTorusParts
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.RadicalsAndLocalizations
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.HomogeneousParameters
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.GoodnessAlongPipes
universe u

section

open IsLocalRing

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.LinkedRegularChartIsGood : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) (k : Type u) [Field k] [Algebra k (FractionRing A)]
    (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Rg : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (τ : Fin r → FractionRing A) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hπ : π ∈ Rg),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Rg → IsNoetherianRing Rg → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π → (∀ D, τ D ≠ 0) →
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces IS C → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C Rg τ →
    Ideal.span {(⟨π, hπ⟩ : Rg)} = (Ideal.span {x : Rg | ∃ a ∈ IS, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) a)}).radical →
    (∀ (Q : Ideal Rg) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal Rg Q → (⟨π, hπ⟩ : Rg) ∉ Q →
      IsRegularLocalRing (Localization.AtPrime Q)) →
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart Rg π (Fin.elim0 : Fin 0 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.goodGradedPi_of_linked_regular_chart : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.LinkedRegularChartIsGood.{u} := by
  intro A _ _ r k _ _ IS C Rg τ π hπ hgr hN hπh hτ hsnc hpipe hradπ hreg
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.forall_homogeneous_snc_good k (FractionRing A) r Rg π hπ hgr hN hπh (by rw [hradπ]; exact Ideal.radical_isRadical _) hreg ?_
  intro Q _ _ hπQ
  obtain ⟨i, l, l', g, hgH, hgX, himg, ht⟩ := hpipe
  have hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul
  have hic : ∀ y, IsIntegral (C.thirdChartAlgebra i l l') y → y ∈ C.thirdChartAlgebra i l l' := fun y hy =>
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.integralClosure_integralClosure_restrictScalars (Algebra.adjoin A (((C.secondChartAlgebra i l) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
      (fun n => n * Ring.inverse (C.jetGenerator i l l')) '' Set.range (C.jetGenerator i l)))).le hy
  set X := C.thirdChartAlgebra i l l'
  have hg0 : g ≠ 0 := by
    obtain ⟨n, c, hc, rfl⟩ := hgH
    intro h0
    exact hc (by
      have : AddMonoidAlgebra.single n c = (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := hinj (by rw [h0, map_zero])
      exact AddMonoidAlgebra.single_eq_zero.1 this)
  have hgu : IsUnit g := isUnit_iff_ne_zero.2 hg0
  have hginv : g⁻¹ = Ring.inverse g := by rw [Ring.inverse_eq_inv']
  set X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹}) with hX1
  have hXcl : ((integralClosure X (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).restrictScalars A : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = X :=
    le_antisymm (fun y hy => hic y hy) (fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : X)))
  have hic1 : ∀ y, IsIntegral X1 y → y ∈ X1 := by
    intro y hy
    have e := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_inverse_integralClosure X hgX hgu
    rw [hXcl, ← hginv] at e
    have : y ∈ (integralClosure (Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹})) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).restrictScalars A := hy
    rw [← e] at this
    exact this
  have hY := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.mem_chartPart_iff_mem_adjoin X1 hic1 τ hτ ht
  set h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := ∏ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹)
  have hX1h : h1 ∈ X1 := prod_mem fun D _ => ht D
  have hu1 : IsUnit h1 := isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun D _ h0 => by
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.weightTwoMonomial_mul_inverse_eq_one τ hτ D; rw [h0, mul_zero] at this; exact zero_ne_one this)
  have hX1h' : h1 ∈ Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse g}) := by
    rw [← hginv]; exact hX1h
  obtain ⟨b, hbX, n, hbn⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.exists_eq_mul_inverse_pow X hgX hgu hX1h'
  rw [Ring.inverse_eq_inv'] at hbn
  have hb0 : b ≠ 0 := fun h0 => hu1.ne_zero (by rw [hbn, h0, zero_mul])
  set h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := g * b with hdef
  have hX : h ∈ X := mul_mem hgX hbX
  have hu : IsUnit h := isUnit_iff_ne_zero.2 (mul_ne_zero hg0 hb0)
  have hbinv : b⁻¹ = h1⁻¹ * g⁻¹ ^ n := by
    rw [hbn, mul_inv, inv_pow, inv_inv, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hg0), mul_one]
  have e1 : Ring.inverse h1 = g ^ (n + 1) * Ring.inverse h := by
    rw [Ring.inverse_eq_inv', hdef, hbn, mul_inv, inv_pow, inv_inv, mul_inv, pow_succ,
      mul_assoc (g ^ n), ← mul_assoc g, mul_inv_cancel₀ hg0, one_mul, mul_comm]
  have e2 : Ring.inverse h = g⁻¹ * (Ring.inverse h1 * g⁻¹ ^ n) := by
    rw [Ring.inverse_eq_inv', hdef, mul_inv, hbinv]
  have e3 : g⁻¹ = b * Ring.inverse h := by
    rw [Ring.inverse_eq_inv', hdef, mul_inv, mul_comm g⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  have hadj : Algebra.adjoin A ((X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h1}) =
      Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h}) := by
    have hiR : Ring.inverse h ∈ Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h}) :=
      Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    have hXR : ∀ x ∈ X, x ∈ Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h}) :=
      fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · refine (Algebra.adjoin_le ?_ : X1 ≤ _) hx
        rintro y (hy | hy)
        · exact hXR y hy
        · rw [Set.mem_singleton_iff.1 hy, e3]
          exact mul_mem (hXR b hbX) hiR
      · rw [Set.mem_singleton_iff.1 hx, e1]
        exact mul_mem (pow_mem (hXR g hgX) _) hiR
    · have hiL : Ring.inverse h1 ∈ Algebra.adjoin A ((X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h1}) :=
        Algebra.subset_adjoin (Set.mem_union_right _ rfl)
      have hX1L : ∀ x ∈ X1, x ∈ Algebra.adjoin A ((X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h1}) :=
        fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
      have hg' : g⁻¹ ∈ Algebra.adjoin A ((X1 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h1}) :=
        hX1L _ (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact hX1L x (Algebra.subset_adjoin (Set.mem_union_left _ hx))
      · rw [Set.mem_singleton_iff.1 hx, e2]
        exact mul_mem hg' (mul_mem hiL (pow_mem hg' _))
  have hmemY : ∀ g : Rg, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h}) :=
    fun g => hadj ▸ (hY _).1 (by rw [← himg]; exact ⟨g, g.2, rfl⟩)
  have hpre : ∀ y ∈ Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse h}), ∃ g : Rg, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r g = y := by
    intro y hy
    have : y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Rg : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by rw [himg]; exact (hY y).2 (hadj ▸ hy)
    obtain ⟨g, hg, rfl⟩ := this
    exact ⟨⟨g, hg⟩, rfl⟩
  have hXsub : ∀ x : X, ∃ g : Rg, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r g = x := fun x => hpre x (Algebra.subset_adjoin (Or.inl x.2))
  choose f hf using hXsub
  have hinjR : ∀ a b : Rg, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r b → a = b :=
    fun a b hab => Subtype.ext (hinj hab)
  let ψ : X →+* Rg :=
    { toFun := f
      map_one' := hinjR _ _ (by simp only [hf, OneMemClass.coe_one, map_one])
      map_mul' := fun a b => hinjR _ _ (by simp only [hf, MulMemClass.coe_mul, map_mul])
      map_zero' := hinjR _ _ (by simp only [hf, ZeroMemClass.coe_zero, map_zero])
      map_add' := fun a b => hinjR _ _ (by simp only [hf, AddMemClass.coe_add, map_add]) }
  have hψ : ∀ x, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = x := hf
  have hψinj : Function.Injective ψ := fun a b hab => Subtype.ext (by rw [← hψ a, ← hψ b, hab])
  obtain ⟨g0, hg0⟩ := hpre (Ring.inverse h) (Algebra.subset_adjoin (Or.inr rfl))
  have hψu : IsUnit (ψ ⟨h, hX⟩) := IsUnit.of_mul_eq_one g0 (hinjR _ _ (by
    rw [MulMemClass.coe_mul, map_mul, hψ, hg0, OneMemClass.coe_one, map_one]
    exact Ring.mul_inverse_cancel h hu))
  have hs : ∀ s : Rg, ∃ (n : ℕ) (b : X), s * ψ ⟨h, hX⟩ ^ n = ψ b := fun s => by
    obtain ⟨b, hb, n, hbn⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.exists_eq_mul_inverse_pow X hX hu (hmemY s)
    refine ⟨n, ⟨b, hb⟩, hinjR _ _ ?_⟩
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hψ, hψ, hbn]
    show b * Ring.inverse h ^ n * h ^ n = b
    rw [mul_assoc, ← mul_pow, Ring.inverse_mul_cancel h hu, one_pow, mul_one]
  let _ : Algebra X Rg := ψ.toAlgebra
  have := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.isLocalization_powers_of ψ hψinj ⟨h, hX⟩ hψu hs
  let _ : Algebra X (Localization.AtPrime Q) := ((algebraMap Rg (Localization.AtPrime Q)).comp ψ).toAlgebra
  let _ : SMul Rg (Localization.AtPrime Q) := Algebra.toSMul
  let _ : SMul X (Localization.AtPrime Q) := Algebra.toSMul
  let _ : SMul X Rg := Algebra.toSMul
  have : IsScalarTower X Rg (Localization.AtPrime Q) := IsScalarTower.of_algebraMap_eq' rfl
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers (⟨h, hX⟩ : X)) (Localization.AtPrime Q) Q
  let φ := IsLocalization.algEquiv (Q.comap (algebraMap X Rg)).primeCompl
    (Localization.AtPrime (Q.comap (algebraMap X Rg))) (Localization.AtPrime Q)
  have hψA : ∀ a : A, ((ψ (algebraMap A X a) : Rg) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) a) := fun a => hinj (by
    rw [hψ, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]
    show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a = _
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), MvPolynomial.algebraMap_eq])
  have hISR : IS.map (ψ.comp (algebraMap A X)) = Ideal.span {x : Rg | ∃ a ∈ IS, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) a)} := by
    show Ideal.span _ = Ideal.span _
    congr 1
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, hψA a⟩
    · rintro ⟨a, ha, hx⟩; exact ⟨a, ha, Subtype.ext ((hψA a).trans hx.symm)⟩
  have hISRQ : Ideal.span {x : Rg | ∃ a ∈ IS, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) a)} ≤ Q := fun x hx => by
    have hx' := Ideal.le_radical hx
    rw [← hradπ] at hx'
    exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hπQ)) hx'
  have hle : IS.map (algebraMap A X) ≤ Q.comap (algebraMap X Rg) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show ψ (algebraMap A X a) ∈ Q
    exact hISRQ (hISR ▸ Ideal.mem_map_of_mem (ψ.comp (algebraMap A X)) ha)
  have hs1 := hsnc i l l' (Q.comap (algebraMap X Rg)) hle
  have hs2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.snc_map_ringEquiv φ.toRingEquiv _ hs1
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.snc_of_radical_eq ?_ hs2
  have hcomp : (φ.toRingEquiv : Localization.AtPrime (Q.comap (algebraMap X Rg)) →+* Localization.AtPrime Q).comp
      (algebraMap A (Localization.AtPrime (Q.comap (algebraMap X Rg)))) =
      (algebraMap Rg (Localization.AtPrime Q)).comp (ψ.comp (algebraMap A X)) := by
    refine RingHom.ext fun a => ?_
    show φ (algebraMap A (Localization.AtPrime (Q.comap (algebraMap X Rg))) a) = algebraMap Rg _ (ψ (algebraMap A X a))
    rw [IsScalarTower.algebraMap_apply A X (Localization.AtPrime (Q.comap (algebraMap X Rg))), AlgEquiv.commutes]
    rfl
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, hISR]
  have e1 : Ideal.span {algebraMap Rg (Localization.AtPrime Q) ⟨π, hπ⟩} =
      (Ideal.span {(⟨π, hπ⟩ : Rg)}).map (algebraMap Rg (Localization.AtPrime Q)) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [e1, hradπ, IsLocalization.map_radical Q.primeCompl (Localization.AtPrime Q), Ideal.radical_idem]

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.GoodnessAlongPipes
