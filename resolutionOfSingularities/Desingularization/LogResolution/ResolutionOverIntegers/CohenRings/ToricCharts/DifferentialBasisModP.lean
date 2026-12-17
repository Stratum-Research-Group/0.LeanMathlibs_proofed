import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RecenteredToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FormallyEtaleOfDifferentialBasis
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.FiniteType
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace RecentredToricChart
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential
open scoped TensorProduct

universe u w

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def RankAddNumVarsEqDimAddPDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) (P : Ideal A) [P.IsPrime] {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (T : SubalgebraToricChart p A Q e α) (δ : ℕ),
    ¬ IsUnit (p : Λ) → unitMonomial e α ∈ nonUnitsIn (localizationAt A P) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p (localizationAt A P) δ → r + T.c = δ

section
variable {S : Type w} [CommRing S]

theorem isUnit_of_isUnit_quotientMk_of_le_jacobson {I : Ideal S} (hI : I ≤ (⊥ : Ideal S).jacobson) (a : S)
    (ha : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← (Ideal.Quotient.mk I).map_one, Ideal.Quotient.eq] at hb
  exact isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (hI hb))

theorem map_mem_jacobson_bot_of_surjective {T : Type*} [CommRing T] (f : S →+* T) (hf : Function.Surjective f) (x : S)
    (hx : x ∈ (⊥ : Ideal S).jacobson) : f x ∈ (⊥ : Ideal T).jacobson := by
  rw [Ideal.mem_jacobson_bot] at hx ⊢
  intro y
  obtain ⟨y, rfl⟩ := hf y
  have := (hx y).map f
  rwa [map_add, map_mul, map_one] at this

end

section
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

theorem kaehlerD_unit_zpow_mem_span (u : Bˣ) (n : ℤ) :
    D R B ((u ^ n : Bˣ) : B) ∈ Submodule.span B {D R B (u : B)} := by
  have hpos : ∀ m : ℕ, D R B ((u : B) ^ m) ∈ Submodule.span B {D R B (u : B)} := by
    intro m
    rw [Derivation.leibniz_pow]
    exact Submodule.smul_of_tower_mem _ m (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hinv : D R B ((u⁻¹ : Bˣ) : B) ∈ Submodule.span B {D R B (u : B)} := by
    have h1 : D R B ((u : B) * ((u⁻¹ : Bˣ) : B)) = 0 := by rw [Units.mul_inv, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : D R B ((u⁻¹ : Bˣ) : B) = -(((u⁻¹ : Bˣ) : B) * ((u⁻¹ : Bˣ) : B)) • D R B (u : B) := by
      have h3 : (u : B) • D R B ((u⁻¹ : Bˣ) : B) = -(((u⁻¹ : Bˣ) : B) • D R B (u : B)) :=
        eq_neg_of_add_eq_zero_left h1
      have h4 := congrArg (fun ω => ((u⁻¹ : Bˣ) : B) • ω) h3
      simp only [smul_smul, Units.inv_mul, one_smul, smul_neg] at h4
      rw [h4, neg_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact hpos m
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Derivation.leibniz_pow]
    exact Submodule.smul_of_tower_mem _ m (Submodule.smul_mem _ _ hinv)

theorem kaehlerD_prod_zpow_mem_span {ι : Type*} (s : Finset ι) (u : ι → Bˣ) (n : ι → ℤ) :
    D R B ((∏ i ∈ s, u i ^ n i : Bˣ) : B) ∈ Submodule.span B (Set.range fun i => D R B (u i : B)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Units.val_mul, Derivation.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    exact Submodule.span_mono (by rintro _ h; rw [Set.mem_singleton_iff.1 h]; exact ⟨i, rfl⟩)
      (kaehlerD_unit_zpow_mem_span (u i) (n i))

theorem span_kaehlerD_eq_top_of_span_quotient (x : B) (hx0 : D R B x = 0) (hxj : x ∈ (⊥ : Ideal B).jacobson)
    (hfg : (⊤ : Submodule B Ω[B⁄R]).FG) {n : ℕ} (w : Fin n → B)
    (hC : Submodule.span (B ⧸ Ideal.span {x}) (Set.range fun j =>
      D R (B ⧸ Ideal.span {x}) (Ideal.Quotient.mk (Ideal.span {x}) (w j))) = ⊤) :
    Submodule.span B (Set.range fun j => D R B (w j)) = ⊤ := by
  set I : Ideal B := Ideal.span {x} with hIdef
  set N := Submodule.span B (Set.range fun j => D R B (w j)) with hN
  have hker : ∀ t : (B ⧸ I) ⊗[B] Ω[B⁄R], mapBaseChange R B (B ⧸ I) t = 0 → t = 0 := by
    intro t ht
    obtain ⟨c, rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange R B (B ⧸ I)
      Ideal.Quotient.mk_surjective t).mp ht
    obtain ⟨z, rfl⟩ := Ideal.toCotangent_surjective _ c
    rw [kerCotangentToTensor_toCotangent]
    have hz : (z : B) ∈ I := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp z.2)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz
    rw [← hb, Derivation.leibniz, hx0, smul_zero, zero_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x), TensorProduct.zero_tmul]
  have hle : (⊤ : Submodule B Ω[B⁄R]) ≤ N ⊔ I • ⊤ := by
    intro ω _
    have hω : KaehlerDifferential.map R R B (B ⧸ I) ω ∈ Submodule.span (B ⧸ I)
        (Set.range fun j => D R (B ⧸ I) (Ideal.Quotient.mk I (w j))) := by rw [hC]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (B ⧸ I)).mp hω
    choose b hb using fun j => Ideal.Quotient.mk_surjective (I := I) (c j)
    set σ : Ω[B⁄R] := ∑ j, b j • D R B (w j) with hσdef
    have hσ : σ ∈ N := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have h1 : mapBaseChange R B (B ⧸ I) (1 ⊗ₜ (ω - σ)) = 0 := by
      rw [mapBaseChange_tmul, one_smul, map_sub, sub_eq_zero, ← hc, hσdef, map_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).symm
      rw [LinearMap.map_smul, map_D, ← hb j, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul Ω[B⁄R] I) (hker _ h1)
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero] at h2
    exact Submodule.mem_sup.mpr ⟨σ, hσ, ω - σ, h2, add_sub_cancel σ ω⟩
  exact eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    ((Ideal.span_singleton_le_iff_mem _).mpr hxj) hle)

end

section
variable {p rb n : ℕ} {Qb : AddSubmonoid (Fin rb → ℤ)} {S : Type w} [CommRing S]

theorem ringHom_ext_addMonoidAlgebra_single (θ θ' : AddMonoidAlgebra (ZMod p) Qb →+* S ⧸ Ideal.span {((p : ℕ) : S)})
    (h : ∀ q : Qb, θ (AddMonoidAlgebra.single q 1) = θ' (AddMonoidAlgebra.single q 1)) : θ = θ' :=
  AddMonoidAlgebra.ringHom_ext (fun b => RingHom.congr_fun
    (RingHom.ext_zmod (θ.comp AddMonoidAlgebra.singleZeroRingHom) (θ'.comp AddMonoidAlgebra.singleZeroRingHom)) b) h

theorem isKaehlerDifferentialBasisModP_of_span_quotient [Fact p.Prime] (T : ToricFPair p Qb n S) (ws : Fin n → S)
    (θ : AddMonoidAlgebra (ZMod p) Qb →+* S ⧸ Ideal.span {((p : ℕ) : S)})
    (hθ : ∀ q : Qb, θ (AddMonoidAlgebra.single q 1) = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q)))
    (x : AddMonoidAlgebra (ZMod p) Qb) (hxj : θ x ∈ (⊥ : Ideal (S ⧸ Ideal.span {((p : ℕ) : S)})).jacobson)
    (hC : letI := θ.toAlgebra
      Submodule.span ((S ⧸ Ideal.span {((p : ℕ) : S)}) ⧸ Ideal.span {θ x}) (Set.range fun j =>
        D (AddMonoidAlgebra (ZMod p) Qb) ((S ⧸ Ideal.span {((p : ℕ) : S)}) ⧸ Ideal.span {θ x})
          (Ideal.Quotient.mk (Ideal.span {θ x}) (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (ws j)))) = ⊤) :
    KaehlerBasisToricChart.IsKaehlerDifferentialBasisModP p T.χ ws := by
  have h1 := T.fe 1 one_pos
  rw [pow_one] at h1
  obtain ⟨φ, hc, hφ⟩ := h1
  have hθφ : φ.comp MvPolynomial.C = θ := ringHom_ext_addMonoidAlgebra_single _ _ fun q => by
    rw [hθ q]; exact hc.1 q
  subst hθφ
  let iRB : Algebra (AddMonoidAlgebra (ZMod p) Qb) (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
    (φ.comp MvPolynomial.C).toAlgebra
  let iPB : Algebra (ToricPolynomialRing (ZMod p) Qb n) (S ⧸ Ideal.span {((p : ℕ) : S)}) := φ.toAlgebra
  have : IsScalarTower (AddMonoidAlgebra (ZMod p) Qb) (ToricPolynomialRing (ZMod p) Qb n) (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyEtale (ToricPolynomialRing (ZMod p) Qb n) (S ⧸ Ideal.span {((p : ℕ) : S)}) := hφ
  let b0 := ((mvPolynomialBasis (AddMonoidAlgebra (ZMod p) Qb) (Fin n)).baseChange
    (S ⧸ Ideal.span {((p : ℕ) : S)})).map
    (tensorKaehlerEquivOfFormallyEtale (AddMonoidAlgebra (ZMod p) Qb) (ToricPolynomialRing (ZMod p) Qb n)
      (S ⧸ Ideal.span {((p : ℕ) : S)}))
  have hfg : (⊤ : Submodule (S ⧸ Ideal.span {((p : ℕ) : S)})
      Ω[(S ⧸ Ideal.span {((p : ℕ) : S)})⁄(AddMonoidAlgebra (ZMod p) Qb)]).FG :=
    (Module.Finite.of_basis b0).fg_top
  have hsp := span_kaehlerD_eq_top_of_span_quotient (R := AddMonoidAlgebra (ZMod p) Qb)
    (algebraMap (AddMonoidAlgebra (ZMod p) Qb) (S ⧸ Ideal.span {((p : ℕ) : S)}) x)
    (Derivation.map_algebraMap _ _) hxj hfg (fun j => Ideal.Quotient.mk _ (ws j)) hC
  have hli : LinearIndependent (S ⧸ Ideal.span {((p : ℕ) : S)})
      (fun j => D (AddMonoidAlgebra (ZMod p) Qb) (S ⧸ Ideal.span {((p : ℕ) : S)})
        (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (ws j))) := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    have hL : Function.Surjective (Fintype.linearCombination (S ⧸ Ideal.span {((p : ℕ) : S)})
        (fun j => D (AddMonoidAlgebra (ZMod p) Qb) (S ⧸ Ideal.span {((p : ℕ) : S)})
          (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (ws j)))) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hsp
    have hg := OrzechProperty.injective_of_surjective_endomorphism
      (b0.equivFun.toLinearMap ∘ₗ Fintype.linearCombination (S ⧸ Ideal.span {((p : ℕ) : S)})
        (fun j => D (AddMonoidAlgebra (ZMod p) Qb) (S ⧸ Ideal.span {((p : ℕ) : S)})
          (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (ws j))))
      (b0.equivFun.surjective.comp hL)
    intro a b hab
    apply hg
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hab]
  exact ⟨φ.comp MvPolynomial.C, hθ, hli, hsp⟩

end

end RecentredToricChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
