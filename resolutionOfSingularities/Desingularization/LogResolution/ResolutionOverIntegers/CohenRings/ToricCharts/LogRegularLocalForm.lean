import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialUniquenessAndUnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FieldFormallySmooth
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ExtendedReesAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FarkasLemma
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonomialIdealWeights
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularWeightFiltration

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {r c : ℕ}

structure KatoForm (R : Subalgebra k K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) : Prop where
  toric : IsToric Q
  mem : ∀ a ∈ Q, unitMonomial e a ∈ R
  yR : ∀ i, y i ∈ R
  maxl : nonUnitsIn R = spanIn R ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = unitMonomial e a} ∪ Set.range y)
  dimq : ringKrullDim (R ⧸ nonUnitMonomialIdeal R e Q) = (c : WithBot ℕ∞)
  dim : ringKrullDim R = ((r + c : ℕ) : WithBot ℕ∞)

theorem unitMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem unitMonomial_zero (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

noncomputable def monomialHom (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (hmem : ∀ a ∈ Q, unitMonomial e a ∈ R) :
    Multiplicative Q →* R where
  toFun a := ⟨unitMonomial e (Multiplicative.toAdd a : Q), hmem _ (Multiplicative.toAdd a).2⟩
  map_one' := by apply Subtype.ext; simp [unitMonomial_zero]
  map_mul' a b := by
    apply Subtype.ext
    simp only [toAdd_mul, AddSubmonoid.coe_add, unitMonomial_add, Subalgebra.coe_mul]

theorem monomialHom_ofAdd_coe_eq_unitMonomial (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (hmem : ∀ a ∈ Q, unitMonomial e a ∈ R) (q : Q) :
    ((monomialHom e Q hmem (Multiplicative.ofAdd q) : R) : K) = unitMonomial e q := rfl

def weightToNat (Q : AddSubmonoid (Fin r → ℤ)) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) :
    Q →+ ℕ where
  toFun a := (l a).toNat
  map_zero' := by simp
  map_add' a b := by
    have h0 : ∀ x ∈ Q, 0 ≤ l x := fun x hx => by
      by_cases h : x = 0
      · simp [h]
      · exact (hl x hx h).le
    have := h0 a a.2; have := h0 b b.2
    simp only [AddSubmonoid.coe_add, map_add]; omega

theorem weight_nonneg_of_mem (Q : AddSubmonoid (Fin r → ℤ)) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a)
    (x : Fin r → ℤ) (hx : x ∈ Q) : 0 ≤ l x := by
  by_cases h : x = 0
  · simp [h]
  · exact (hl x hx h).le

theorem coe_weightToNat (Q : AddSubmonoid (Fin r → ℤ)) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) (q : Q) :
    ((weightToNat Q l hl q : ℕ) : ℤ) = l q := by
  have := weight_nonneg_of_mem Q l hl q q.2
  simp only [weightToNat, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; omega

theorem eq_zero_of_weightToNat_eq_zero (Q : AddSubmonoid (Fin r → ℤ)) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) :
    ∀ q, weightToNat Q l hl q = 0 → q = 0 := by
  intro q hq
  by_contra h
  have := hl q q.2 (fun h' => h (Subtype.ext h'))
  simp [weightToNat] at hq; omega

variable {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}

theorem isSharp (H : KatoForm R e Q y) : IsSharp Q := by
  intro a ha hna
  by_contra h0
  have h1 : unitMonomial e a ∈ nonUnitsIn R := by
    rw [H.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
  refine h1.2 ⟨H.mem a ha, unitMonomial_ne_zero e a, ?_⟩
  have h2 : unitMonomial e a * unitMonomial e (-a) = 1 := by rw [← unitMonomial_add, add_neg_cancel, unitMonomial_zero]
  rw [inv_eq_of_mul_eq_one_right h2]; exact H.mem _ hna

section
variable [IsLocalRing R]

theorem monomialHom_ofAdd_mem_maximalIdeal (H : KatoForm R e Q y) (q : Q) (hq : q ≠ 0) :
    monomialHom e Q H.mem (Multiplicative.ofAdd q) ∈ maximalIdeal R := by
  apply mem_maximalIdeal_of_mem_nonUnitsIn
  rw [H.maxl]
  exact Submodule.subset_span (Or.inl ⟨q, q.2, fun h => hq (Subtype.ext h), rfl⟩)

theorem weightFiltration_ideal_one_eq_nonUnitMonomialIdeal (H : KatoForm R e Q y) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) :
    (weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl)).F 1 = nonUnitMonomialIdeal R e Q := by
  change weightIdeal _ _ 1 = _
  rw [weightIdeal_one_eq_nonzeroMonomialIdeal _ _ (eq_zero_of_weightToNat_eq_zero Q l hl), nonzeroMonomialIdeal, nonUnitMonomialIdeal]
  congr 1; ext x
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, q.2, fun h => hq (Subtype.ext h), rfl⟩
  · rintro ⟨a, ha, ha0, hx⟩
    exact ⟨⟨a, ha⟩, fun h => ha0 (congrArg Subtype.val h), Subtype.ext hx⟩

def parameter (H : KatoForm R e Q y) (i : Fin c) : R := ⟨y i, H.yR i⟩

theorem maximalIdeal_le_nonUnitMonomialIdeal_sup_span (H : KatoForm R e Q y) :
    maximalIdeal R ≤ nonUnitMonomialIdeal R e Q ⊔ Ideal.span (Set.range (parameter H)) := by
  intro x hx
  have h1 : (x : K) ∈ nonUnitsIn R := ⟨x.2, not_isUnitIn_of_mem_maximalIdeal hx⟩
  rw [H.maxl] at h1
  obtain ⟨_, h2⟩ := exists_mem_ideal_span_of_mem_spanIn _ (by
    rintro _ (⟨a, ha, -, rfl⟩ | ⟨i, rfl⟩)
    · exact H.mem a ha
    · exact H.yR i) h1
  rw [Set.preimage_union, Ideal.span_union] at h2
  refine (sup_le_sup (le_of_eq ?_) (Ideal.span_mono ?_) :
    _ ≤ nonUnitMonomialIdeal R e Q ⊔ Ideal.span (Set.range (parameter H))) h2
  · rw [nonUnitMonomialIdeal]; rfl
  · rintro z ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩

theorem nonUnitMonomialIdeal_le_maximalIdeal (H : KatoForm R e Q y) : nonUnitMonomialIdeal R e Q ≤ maximalIdeal R := by
  rw [nonUnitMonomialIdeal, Ideal.span_le]
  rintro x ⟨a, ha, ha0, hx⟩
  have := monomialHom_ofAdd_mem_maximalIdeal H ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
  have e' : x = monomialHom e Q H.mem (Multiplicative.ofAdd ⟨a, ha⟩) := Subtype.ext hx
  rw [e']; exact this

theorem parameter_mem_maximalIdeal (H : KatoForm R e Q y) (i : Fin c) : parameter H i ∈ maximalIdeal R := by
  apply mem_maximalIdeal_of_mem_nonUnitsIn
  rw [H.maxl]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

theorem isRegularLocalRing_quotient_nonUnitMonomialIdeal [IsNoetherianRing R] (H : KatoForm R e Q y) :
    IsRegularLocalRing (R ⧸ nonUnitMonomialIdeal R e Q) := by
  set I := nonUnitMonomialIdeal R e Q
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (nonUnitMonomialIdeal_le_maximalIdeal H)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have mk_mem : ∀ x ∈ maximalIdeal R, Ideal.Quotient.mk I x ∈ maximalIdeal (R ⧸ I) := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hw
    have h4 : x * w' ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hx
    have := sub_mem h4 (nonUnitMonomialIdeal_le_maximalIdeal H hw)
    simp only [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have heq : maximalIdeal (R ⧸ I) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk I (parameter H i)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hx : x ∈ maximalIdeal R := by
        by_contra h
        rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
        exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hz)) (h.map _)
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (maximalIdeal_le_nonUnitMonomialIdeal_sup_span H hx)
      rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        ← Set.range_comp] at this
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact mk_mem _ (parameter_mem_maximalIdeal H i)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [heq, H.dimq]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ I)
    (Set.finite_range (fun i => Ideal.Quotient.mk I (parameter H i)))
  have h2 : (Set.range fun i => Ideal.Quotient.mk I (parameter H i)).ncard ≤ c := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  exact_mod_cast h1.trans h2

theorem spanFinrank_eq (H : KatoForm R e Q y) : MonoidAlgebraDimension.spanFinrank Q = r := by
  have h : Submodule.span ℤ (Q : Set (Fin r → ℤ)) = ⊤ := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.span_int_eq_addSubgroupClosure, H.toric.2.2]; rfl
  unfold MonoidAlgebraDimension.spanFinrank; rw [h, finrank_top, Module.finrank_fin_fun]

theorem bijective_monoidAlgebraToAssociatedGraded_and_isDomain [IsNoetherianRing R] (hbb : KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u})
    (H : KatoForm R e Q y) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) :
    Function.Bijective (monoidAlgebraToAssociatedGraded (monomialHom e Q H.mem) (weightToNat Q l hl)) ∧
      IsDomain (associatedGraded (weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl))) := by
  have hF := weightFiltration_ideal_one_eq_nonUnitMonomialIdeal H l hl
  have hdom : IsDomain (R ⧸ (weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl)).F 1) := by
    rw [hF]; exact hreg _ (isRegularLocalRing_quotient_nonUnitMonomialIdeal H)
  have hdim : ringKrullDim R = ringKrullDim (R ⧸ (weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl)).F 1) +
      (MonoidAlgebraDimension.spanFinrank Q : WithBot ℕ∞) := by
    rw [hF, H.dim, H.dimq, spanFinrank_eq H]; push_cast; exact add_comm _ _
  obtain ⟨h1, h2, -⟩ := bijective_and_isDomain_of_ringKrullDim_eq (monomialHom e Q H.mem) (weightToNat Q l hl) hbb H.toric.1 (eq_zero_of_weightToNat_eq_zero Q l hl)
    (monomialHom_ofAdd_mem_maximalIdeal H) hdim
  exact ⟨h1, h2⟩

end
end MonomialIdealWeights
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
