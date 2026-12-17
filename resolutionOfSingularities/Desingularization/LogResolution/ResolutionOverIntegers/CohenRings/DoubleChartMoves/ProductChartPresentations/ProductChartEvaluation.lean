import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.EtaleQuotients.PrimeOrUnitOfRegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

namespace PrimeCoordinates

open MvPolynomial Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.RegularQuotientByPrime

universe u

variable {κ Kb KY : Type u} [Field κ] [Field Kb] [Algebra κ Kb] [Field KY] [Algebra κ KY]

noncomputable def evalRingHom (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY) :
    MvPolynomial (Fin N1) B →+* KY :=
  eval₂Hom (ib.toRingHom.comp B.val.toRingHom) β

theorem evalRingHom_C (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY) (b : B) :
    evalRingHom ib B β (C b) = ib (b : Kb) := by simp [evalRingHom]

theorem evalRingHom_X (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY) (j : Fin N1) :
    evalRingHom ib B β (X j) = β j := by simp [evalRingHom]

theorem evalRingHom_injective (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY)
    (hind : AlgebraicIndependent ib.fieldRange β) : Function.Injective (evalRingHom ib B β) := by
  let φ : B →+* ib.fieldRange :=
    { toFun := fun b => ⟨ib (b : Kb), ⟨b, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  have hφ : Function.Injective φ := by
    intro a b hab
    have : ib (a : Kb) = ib (b : Kb) := congrArg Subtype.val hab
    exact Subtype.ext (ib.toRingHom.injective this)
  have heq : ∀ c, evalRingHom ib B β c = aeval β (map φ c) := by
    intro c
    simp only [evalRingHom, coe_eval₂Hom, aeval_def, eval₂_map]
    rfl
  intro c d hcd
  rw [heq, heq] at hcd
  exact map_injective φ hφ (hind hcd)

noncomputable def evalAlgHom (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY) :
    MvPolynomial (Fin N1) B →ₐ[κ] KY :=
  { evalRingHom ib B β with
    commutes' := fun c => by
      show evalRingHom ib B β (C (algebraMap κ B c)) = _
      rw [evalRingHom_C]; simp }

theorem exists_evalRingHom_eq_of_mem_adjoin (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY) {h : KY}
    (hh : h ∈ Algebra.adjoin κ ((ib '' (B : Set Kb)) ∪ Set.range β)) : ∃ H, evalRingHom ib B β H = h := by
  have : Algebra.adjoin κ ((ib '' (B : Set Kb)) ∪ Set.range β) ≤ (evalAlgHom ib B β).range := by
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨b, hb, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨C ⟨b, hb⟩, evalRingHom_C ib B β ⟨b, hb⟩⟩
    · exact ⟨X j, evalRingHom_X ib B β j⟩
  obtain ⟨H, hH⟩ := this hh
  exact ⟨H, hH⟩

section

variable (ib : Kb →ₐ[κ] KY) (B : Subalgebra κ Kb) {N1 : ℕ} (β : Fin N1 → KY) (h : KY)

theorem evalRingHom_mem_productChart (c : MvPolynomial (Fin N1) B) : evalRingHom ib B β c ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β B h := by
  induction c using MvPolynomial.induction_on with
  | C b => rw [evalRingHom_C]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, b.2, rfl⟩))
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, evalRingHom_X]; exact mul_mem hp (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))

theorem prime_or_isUnit_of_mem_spec_productChart (hind : AlgebraicIndependent ib.fieldRange β) (hh0 : h ≠ 0)
    (hh : h ∈ Algebra.adjoin κ ((ib '' (B : Set Kb)) ∪ Set.range β)) (x : B)
    (hreg : IsRegularRing (B ⧸ Ideal.span {x})) (hx0 : (x : Kb) ≠ 0) :
    ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β B h),
      ∃ hk : ib (x : Kb) ∈ R, Prime (⟨_, hk⟩ : R) ∨ IsUnit (⟨_, hk⟩ : R) := by
  rintro R ⟨p, hp, rfl⟩
  have := hp
  let A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β B h
  have hAR : A ≤ localizationAt A p := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  let evA' : MvPolynomial (Fin N1) B →+* A := (evalRingHom ib B β).codRestrict A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.PrimeCoordinates.evalRingHom_mem_productChart ib B β h)
  let Q := p.comap evA'
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have := hQ
  let evR : MvPolynomial (Fin N1) B →+* localizationAt A p := (Subalgebra.inclusion hAR).toRingHom.comp evA'
  have hevR : ∀ c, ((evR c : localizationAt A p) : KY) = evalRingHom ib B β c := fun _ => rfl
  let _ := evR.toAlgebra
  have hne : ∀ s, s ∉ Q → evalRingHom ib B β s ≠ 0 := by
    intro s hs h0
    apply hs
    show evA' s ∈ p
    have : evA' s = 0 := Subtype.ext h0
    rw [this]; exact p.zero_mem
  let Fr : Subalgebra κ KY :=
    { carrier := {z | ∃ a s, s ∉ Q ∧ z * evalRingHom ib B β s = evalRingHom ib B β a}
      mul_mem' := by
        rintro z1 z2 ⟨a1, s1, hs1, h1⟩ ⟨a2, s2, hs2, h2⟩
        refine ⟨a1 * a2, s1 * s2, fun hm => (hQ.mem_or_mem hm).elim hs1 hs2, ?_⟩
        rw [map_mul, map_mul]; linear_combination (z2 * evalRingHom ib B β s2) * h1 + (evalRingHom ib B β a1) * h2
      add_mem' := by
        rintro z1 z2 ⟨a1, s1, hs1, h1⟩ ⟨a2, s2, hs2, h2⟩
        refine ⟨a1 * s2 + a2 * s1, s1 * s2, fun hm => (hQ.mem_or_mem hm).elim hs1 hs2, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]
        linear_combination (evalRingHom ib B β s2) * h1 + (evalRingHom ib B β s1) * h2
      algebraMap_mem' := fun c => ⟨C (algebraMap κ B c), 1, hQ.ne_top ∘ (Ideal.eq_top_of_isUnit_mem _ · isUnit_one),
        by rw [map_one, mul_one, evalRingHom_C]; simp⟩ }
  have h1Q : (1 : MvPolynomial (Fin N1) B) ∉ Q := fun h1 => hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨H, hH⟩ := exists_evalRingHom_eq_of_mem_adjoin ib B β hh
  have hAF : A ≤ Fr := by
    show Algebra.adjoin κ _ ≤ Fr
    rw [Algebra.adjoin_le_iff]
    rintro z ((⟨b, hb, rfl⟩ | ⟨j, rfl⟩) | hz)
    · exact ⟨C ⟨b, hb⟩, 1, h1Q, by rw [map_one, mul_one]; exact (evalRingHom_C ib B β ⟨b, hb⟩).symm⟩
    · exact ⟨X j, 1, h1Q, by rw [map_one, mul_one]; exact (evalRingHom_X ib B β j).symm⟩
    · rw [Set.mem_singleton_iff] at hz; subst hz
      refine ⟨1, H, ?_, by rw [map_one, hH, inv_mul_cancel₀ hh0]⟩
      intro hHQ
      have hinv : h⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr rfl)
      have : (1 : A) = evA' H * ⟨h⁻¹, hinv⟩ := Subtype.ext (by
        show (1 : KY) = evalRingHom ib B β H * h⁻¹; rw [hH, mul_inv_cancel₀ hh0])
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (this ▸ Ideal.mul_mem_right _ p hHQ) isUnit_one)
  have hRF : localizationAt A p ≤ Fr := by
    rw [localizationAt, Algebra.adjoin_le_iff]
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hAF hz
    · obtain ⟨a, s, hs, has⟩ := hAF b.2
      have hb0 : (b : KY) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
      refine ⟨s, a, ?_, ?_⟩
      · intro haQ
        have : evA' a = b * evA' s := Subtype.ext (by show evalRingHom ib B β a = _ * evalRingHom ib B β s; rw [has])
        have hm : b * evA' s ∈ p := this ▸ haQ
        exact (hp.mem_or_mem hm).elim hb hs
      · rw [← has, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  have hloc : IsLocalization.AtPrime (localizationAt A p) Q :=
    { map_units := by
        rintro ⟨s, hs⟩
        have hs' : evA' s ∉ p := hs
        have hmem : (evalRingHom ib B β s)⁻¹ ∈ localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨evA' s, hs', rfl⟩)
        exact isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ (hne s hs))⟩
      surj := by
        intro z
        obtain ⟨a, s, hs, has⟩ := hRF z.2
        exact ⟨(a, ⟨s, hs⟩), Subtype.ext has⟩
      exists_of_eq := by
        intro c d hcd
        have : evalRingHom ib B β c = evalRingHom ib B β d := congrArg Subtype.val hcd
        exact ⟨1, by rw [evalRingHom_injective ib B β hind this]⟩ }
  have hregC : IsRegularRing (MvPolynomial (Fin N1) B ⧸ Ideal.span {(C x : MvPolynomial (Fin N1) B)}) := by
    have : IsRegularRing (B ⧸ Ideal.span {x}) := hreg
    have hI : Ideal.map (C : B →+* MvPolynomial (Fin N1) B) (Ideal.span {x}) = Ideal.span {C x} := by
      rw [Ideal.map_span, Set.image_singleton]
    exact IsRegularRing.of_ringEquiv ((quotientEquivQuotientMvPolynomial (σ := Fin N1) (Ideal.span {x})).toRingEquiv.trans
      (Ideal.quotEquivOfEq hI))
  have hval : ((algebraMap (MvPolynomial (Fin N1) B) (localizationAt A p) (C x) : localizationAt A p) : KY) = ib (x : Kb) := evalRingHom_C ib B β x
  have hy0 : algebraMap (MvPolynomial (Fin N1) B) (localizationAt A p) (C x) ≠ 0 := by
    intro h0
    have : ib (x : Kb) = 0 := by rw [← hval, h0]; rfl
    exact hx0 (ib.toRingHom.injective (this.trans (map_zero _).symm))
  have hk : ib (x : Kb) ∈ localizationAt A p := hval ▸ (algebraMap (MvPolynomial (Fin N1) B) (localizationAt A p) (C x)).2
  refine ⟨hk, ?_⟩
  have heq : algebraMap (MvPolynomial (Fin N1) B) (localizationAt A p) (C x) = ⟨_, hk⟩ := Subtype.ext hval
  rw [← heq]
  exact Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.RegularQuotientByPrime.prime_or_isUnit_algebraMap_of_isRegularRing_quotient Q (C x) hregC hy0

end

end PrimeCoordinates

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
