import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodCharts
import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
open IntermediateField Polynomial

universe u
namespace Desingularization.SemistableReduction.GoodCharts.PotentialDecrease

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem essFiniteType_sup_adjoin {l : IntermediateField k Ω} (hl : Algebra.EssFiniteType k l) (x : Ω) :
    Algebra.EssFiniteType k (l ⊔ k⟮x⟯ : IntermediateField k Ω) := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.essFiniteType_iff.1 hl
  refine IntermediateField.essFiniteType_iff.2 ⟨insert x s, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, adjoin_union, hs, sup_comm]

theorem isIntegral_mono {l L : IntermediateField k Ω} (hle : l ≤ L) {x : Ω} (hx : IsIntegral l x) :
    IsIntegral L x := by
  let : Algebra l L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower l L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_trans {l L : IntermediateField k Ω} (hle : l ≤ L) (hL : ∀ b ∈ L, IsIntegral l b)
    {x : Ω} (hx : IsIntegral L x) : IsIntegral l x := by
  let : Algebra l L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower l L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral l L := ⟨fun b => by
    have h := hL b b.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom l L Ω) (algebraMap L Ω).injective).1 h⟩
  exact _root_.isIntegral_trans x hx

theorem isIntegral_of_mem_sup_adjoin {l : IntermediateField k Ω} {a : Ω} (ha : IsIntegral l a) :
    ∀ b ∈ (l ⊔ k⟮a⟯ : IntermediateField k Ω), IsIntegral l b := by
  intro b hb
  rw [← restrictScalars_adjoin_eq_sup] at hb
  have := adjoin.finiteDimensional ha
  have : IsIntegral l (⟨b, hb⟩ : l⟮a⟯) := IsIntegral.of_finite l _
  exact this.map (IsScalarTower.toAlgHom l l⟮a⟯ Ω)

theorem trdeg_eq_of_forall_isIntegral {l L : IntermediateField k Ω} (hle : l ≤ L) (hL : ∀ b ∈ L, IsIntegral l b) :
    Algebra.trdeg k L = Algebra.trdeg k l := by
  let : Algebra l L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k l L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower l L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic l L := by
    constructor
    intro b
    have h := hL b b.2
    exact ((isIntegral_algHom_iff (IsScalarTower.toAlgHom l L Ω) (algebraMap L Ω).injective).1 h).isAlgebraic
  have := trdeg_add_eq k l (A := L)
  rw [trdeg_eq_zero (R := l) (A := L), add_zero] at this
  exact this.symm

theorem roots_taylor (ψ : Polynomial Ω) (a : Ω) :
    (taylor a ψ).roots = ψ.roots.map (fun τ => τ - a) := by
  classical
  ext x
  rw [Polynomial.count_roots, rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, taylor_taylor]
  have h : Multiset.count x (ψ.roots.map fun τ => τ - a) = Multiset.count (x + a) ψ.roots := by
    have := Multiset.count_map_eq_count' (fun τ => τ - a) ψ.roots (sub_left_injective) (x + a)
    simpa using this
  rw [h, Polynomial.count_roots, rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]

theorem relfinrank_sup_adjoin (F : IntermediateField k Ω) {x : Ω} (hx : IsIntegral F x) :
    relfinrank F (F ⊔ k⟮x⟯) = (minpoly F x).natDegree := by
  rw [relfinrank_eq_finrank_of_le (le_sup_left : F ≤ F ⊔ k⟮x⟯)]
  have : extendScalars (le_sup_left : F ≤ F ⊔ k⟮x⟯) = F⟮x⟯ := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  rw [this, adjoin.finrank hx]

theorem natDegree_minpoly_le_of_le {A B : IntermediateField k Ω} (h : A ≤ B) {x : Ω}
    (hx : IsIntegral A x) : (minpoly B x).natDegree ≤ (minpoly A x).natDegree := by
  let : Algebra A B := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hd := minpoly.dvd_map_of_isScalarTower A B x
  have hm := (minpoly.monic hx).map (algebraMap A B)
  calc _ ≤ ((minpoly A x).map (algebraMap A B)).natDegree := natDegree_le_of_dvd hd hm.ne_zero
    _ = _ := natDegree_map _

theorem natDegree_minpoly_sub {E : IntermediateField k Ω} {a : Ω} (ha : a ∈ E) (x : Ω) :
    (minpoly E (x - a)).natDegree = (minpoly E x).natDegree := by
  have := minpoly.sub_algebraMap x (⟨a, ha⟩ : E)
  rw [show x - algebraMap E Ω ⟨a, ha⟩ = x - a from rfl] at this
  rw [this, natDegree_comp, natDegree_X_add_C, mul_one]

theorem natDegree_minpoly_lt_of_mem_sup_adjoin {E E' : IntermediateField k Ω} {a τ : Ω} (hτ : IsIntegral E τ)
    (haτ : a ∈ (E ⊔ k⟮τ⟯ : IntermediateField k Ω)) (haE : a ∉ E)
    (hE' : (E ⊔ k⟮a⟯ : IntermediateField k Ω) ≤ E') :
    (minpoly E' τ).natDegree < (minpoly E τ).natDegree := by
  have h1 : E ≤ E ⊔ k⟮a⟯ := le_sup_left
  have h2 : (E ⊔ k⟮a⟯ : IntermediateField k Ω) ≤ E ⊔ k⟮τ⟯ :=
    sup_le le_sup_left (adjoin_simple_le_iff.2 haτ)
  have hM : ((E ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮τ⟯ : IntermediateField k Ω) = E ⊔ k⟮τ⟯ :=
    le_antisymm (sup_le h2 le_sup_right) (sup_le (h1.trans le_sup_left) le_sup_right)
  have ha : IsIntegral E a := isIntegral_of_mem_sup_adjoin hτ a haτ
  have hτ1 : IsIntegral (E ⊔ k⟮a⟯ : IntermediateField k Ω) τ := isIntegral_mono h1 hτ
  have hmul := relfinrank_mul_relfinrank h1 h2
  rw [relfinrank_sup_adjoin E hτ, ← hM, relfinrank_sup_adjoin _ hτ1, relfinrank_sup_adjoin E ha] at hmul
  have h2le : 2 ≤ (minpoly E a).natDegree := by
    rw [minpoly.two_le_natDegree_iff ha]
    rintro ⟨b, rfl⟩
    exact haE b.2
  have hpos := minpoly.natDegree_pos hτ
  have hlt : (minpoly (E ⊔ k⟮a⟯ : IntermediateField k Ω) τ).natDegree < (minpoly E τ).natDegree := by
    nlinarith
  exact (natDegree_minpoly_le_of_le hE' hτ1).trans_lt hlt

end Desingularization.SemistableReduction.GoodCharts.PotentialDecrease
