import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
import Desingularization.SemistableReduction.LogChartAlgebra.IntegrallyClosedSupportedIn
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones AddMonoidAlgebra
universe u

namespace NormalMonoidAlgebras

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  simp [laurentMonomial]

noncomputable def monomial (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) : K :=
  laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n

noncomputable def monomialHom (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Multiplicative (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) →* K where
  toFun t := monomial e Q y W (Multiplicative.toAdd t)
  map_one' := by simp [monomial, laurentMonomial_zero]
  map_mul' a b := by
    simp only [monomial, toAdd_mul, Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add, laurentMonomial_add]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    ring

noncomputable def monoidAlgebraToField (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    AddMonoidAlgebra k (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) →ₐ[k] K :=
  lift k K _ (monomialHom e Q y W)

theorem monoidAlgebraToField_apply (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (x) :
    monoidAlgebraToField (k := k) e Q y W x = x.coeff.sum fun a b => b • monomial e Q y W a := by
  rw [monoidAlgebraToField, lift_apply]; rfl

theorem monoidAlgebraToField_injective (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (h : MonomialsLinearIndependent (k := k) e Q y W) : Function.Injective (monoidAlgebraToField (k := k) e Q y W) := by
  intro x x' hxx
  rw [monoidAlgebraToField_apply, monoidAlgebraToField_apply] at hxx
  have h2 : Finsupp.linearCombination k (monomial e Q y W) x.coeff =
      Finsupp.linearCombination k (monomial e Q y W) x'.coeff := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]; exact hxx
  exact coeff_injective (h h2)

theorem monomial_mem_monomialSubalgebra (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (t) :
    monomial e Q y W t ∈ monomialSubalgebra (k := k) e Q y W := by
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨t.1, t.1.2, rfl⟩))) ?_
  refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _
  rcases i with i | i
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem range_monoidAlgebraToField (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    (monoidAlgebraToField (k := k) e Q y W).range = monomialSubalgebra (k := k) e Q y W := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change monoidAlgebraToField (k := k) e Q y W x ∈ _
    rw [monoidAlgebraToField_apply]
    exact Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (monomial_mem_monomialSubalgebra e Q y W a) _
  · refine Algebra.adjoin_le ?_
    rintro f ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨single (⟨a, ha⟩, 0) 1, ?_⟩
      simp [monoidAlgebraToField, lift_single, monomialHom, monomial]
    · refine ⟨single (0, Finsupp.single (Sum.inl i) 1) 1, ?_⟩
      simp [monoidAlgebraToField, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]
    · refine ⟨single (0, Finsupp.single (Sum.inr i) 1) 1, ?_⟩
      simp [monoidAlgebraToField, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]

end

section
variable {k : Type u} [Field k] {r c d : ℕ}

abbrev CoordIndex (r c d : ℕ) := Fin r ⊕ (Fin c ⊕ Fin d)

noncomputable def exponentEmbedding (Q : AddSubmonoid (Fin r → ℤ)) : Q × ((Fin c ⊕ Fin d) →₀ ℕ) →+ (CoordIndex r c d → ℤ) where
  toFun t := Sum.elim (t.1 : Fin r → ℤ) (fun i => (t.2 i : ℤ))
  map_zero' := by funext i; rcases i with i | i <;> simp
  map_add' a b := by funext i; rcases i with i | i <;> simp

noncomputable def productMonoidImage (c d : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (CoordIndex r c d → ℤ) :=
  AddMonoidHom.mrange (exponentEmbedding (c := c) (d := d) Q)

theorem mem_productMonoidImage_iff (Q : AddSubmonoid (Fin r → ℤ)) (a : CoordIndex r c d → ℤ) :
    a ∈ productMonoidImage c d Q ↔ (fun i => a (Sum.inl i)) ∈ Q ∧ ∀ i, 0 ≤ a (Sum.inr i) := by
  rw [productMonoidImage, AddMonoidHom.mem_mrange]
  constructor
  · rintro ⟨⟨q, v⟩, rfl⟩
    exact ⟨q.2, fun i => by simp [exponentEmbedding]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨_, h1⟩, Finsupp.equivFunOnFinite.symm fun i => (a (Sum.inr i)).toNat), ?_⟩
    funext i
    rcases i with i | i
    · rfl
    · simpa [exponentEmbedding] using h2 i

theorem exponentEmbedding_injective (Q : AddSubmonoid (Fin r → ℤ)) : Function.Injective (exponentEmbedding (c := c) (d := d) Q) := by
  rintro ⟨q, v⟩ ⟨q', v'⟩ h
  have h1 : (q : Fin r → ℤ) = q' := funext fun i => by simpa [exponentEmbedding] using congrFun h (Sum.inl i)
  have h2 : v = v' := Finsupp.ext fun i => by simpa [exponentEmbedding] using congrFun h (Sum.inr i)
  rw [Subtype.ext h1, h2]

theorem fg_productMonoidImage (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG) : (productMonoidImage c d Q).FG := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  have : AddMonoid.FG ((Fin c ⊕ Fin d) →₀ ℕ) := Module.Finite.iff_addMonoid_fg.1 inferInstance
  rw [productMonoidImage, AddMonoidHom.mrange_eq_map]
  exact AddMonoid.FG.fg_top.map _

theorem mem_productMonoidImage_of_nsmul_mem (Q : AddSubmonoid (Fin r → ℤ)) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ productMonoidImage c d Q → a ∈ productMonoidImage c d Q := by
  intro a n hn h
  rw [mem_productMonoidImage_iff] at h ⊢
  refine ⟨hsat _ n hn h.1, fun i => ?_⟩
  have := h.2 i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn)).1 this

theorem exists_add_mem_productMonoidImage (Q : AddSubmonoid (Fin r → ℤ)) (hcl : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    ∀ g, ∃ c' ∈ productMonoidImage c d Q, c' + g ∈ productMonoidImage c d Q := by
  intro g
  obtain ⟨c1, hc1, hc1g⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.NormalAffineMonoid.exists_add_mem_of_closure_eq_top Q hcl (fun i => g (Sum.inl i))
  refine ⟨Sum.elim c1 (fun i => |g (Sum.inr i)|), ?_, ?_⟩ <;> rw [mem_productMonoidImage_iff]
  · exact ⟨hc1, fun i => by simp⟩
  · refine ⟨hc1g, fun i => ?_⟩
    simp only [Pi.add_apply, Sum.elim_inr]
    linarith [neg_abs_le (g (Sum.inr i))]

noncomputable def mapExponentEmbedding (Q : AddSubmonoid (Fin r → ℤ)) :
    AddMonoidAlgebra k (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) →ₐ[k] AddMonoidAlgebra k (CoordIndex r c d → ℤ) :=
  mapDomainAlgHom k k (exponentEmbedding Q)

theorem range_mapExponentEmbedding (Q : AddSubmonoid (Fin r → ℤ)) :
    (mapExponentEmbedding (k := k) (c := c) (d := d) Q).range = supportedIn (k := k) (productMonoidImage c d Q) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    intro a ha
    change a ∈ (mapDomain (exponentEmbedding Q) x).coeff.support at ha
    rw [coeff_mapDomain] at ha
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
    exact AddMonoidHom.mem_mrange.2 ⟨p, rfl⟩
  · intro x hx
    rw [← sum_coeff_single x]
    refine Subalgebra.sum_mem _ fun a ha => ?_
    obtain ⟨p, rfl⟩ := AddMonoidHom.mem_mrange.1 (hx a ha)
    exact ⟨single p (x.coeff (exponentEmbedding Q p)), by simp [mapExponentEmbedding, mapDomain_single]⟩

end

end NormalMonoidAlgebras

open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.NormalAffineMonoid in
theorem saturatedMonoidAlgebraIsNormal (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : SaturatedMonoidAlgebraIsNormal k := by
  intro K _ _ r c d e Q y W hfg hsat hcl hli
  have hIC := isIntegrallyClosed_supportedIn (k := k) (Fintype.card (CoordIndex r c d))
    (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (CoordIndex r c d)).symm).toAddEquiv
    (productMonoidImage c d Q) (fg_productMonoidImage Q hfg) (mem_productMonoidImage_of_nsmul_mem Q hsat) (exists_add_mem_productMonoidImage Q hcl)
  have e1 : AddMonoidAlgebra k (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) ≃ₐ[k] monomialSubalgebra (k := k) e Q y W :=
    (AlgEquiv.ofInjective _ (monoidAlgebraToField_injective e Q y W hli)).trans
      (Subalgebra.equivOfEq _ _ (range_monoidAlgebraToField e Q y W))
  have e2 : AddMonoidAlgebra k (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) ≃ₐ[k]
      supportedIn (k := k) (productMonoidImage c d Q) :=
    (AlgEquiv.ofInjective (mapExponentEmbedding (k := k) (c := c) (d := d) Q)
      (fun a b h => mapDomain_injective (exponentEmbedding_injective Q) h)).trans
      (Subalgebra.equivOfEq _ _ (range_mapExponentEmbedding Q))
  exact IsIntegrallyClosed.of_equiv (e2.symm.trans e1).toRingEquiv

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
