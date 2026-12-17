import Foliation.Algebra.InertiaFieldSetting
import Foliation.Algebra.InertiaResidueField
import Foliation.Algebra.UnramifiedOfMonogenic

universe u

namespace Foliation.Algebra

section

open Polynomial IntermediateField
open scoped Pointwise

attribute [local instance] galoisActionIntegralClosure integralClosureAlgebraOverIntermediate

variable {P F N : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field F] [Field N]
  [Algebra P F] [IsFractionRing P F] [Algebra F N] [Algebra P N] [IsScalarTower P F N]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem formallyUnramified_of_le_inertiaField [IsNoetherianRing P] [FiniteDimensional F N] [IsGalois F N]
    (NN : Ideal (integralClosure P N)) [NN.IsPrime]
    (I : Subgroup (N ≃ₐ[F] N))
    (hI : ∀ σ : N ≃ₐ[F] N, σ ∈ I ↔
      ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN)
    (F' : IntermediateField F N) (hF' : F' ≤ IntermediateField.fixedField I) :
    Algebra.FormallyUnramified P (Localization.AtPrime (NN.comap
          (Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N)))) := by
  classical
  let B := integralClosure P N
  let B' := integralClosureIn P F'
  let H := F'.fixingSubgroup
  have hIH : I ≤ H := (IntermediateField.le_iff_le I F').1 hF'
  let q : Ideal B' := NN.comap (algebraMap B' B)
  let p : Ideal P := NN.comap (algebraMap P B)
  have : NN.LiesOver p := ⟨rfl⟩
  have : NN.LiesOver q := ⟨rfl⟩
  have : q.IsPrime := Ideal.IsPrime.comap _
  have : Module.Finite P B := IsIntegralClosure.finite P F N B

  obtain ⟨b, hbNN, hb⟩ : ∃ b : B', algebraMap B' B b ∉ NN ∧ ∀ d : N ≃ₐ[F] N, d • NN = NN →
      d • algebraMap B' B b - algebraMap B' B b ∈ NN → d ∈ H := by
    let K0 := FractionRing (P ⧸ p)
    let L := FractionRing (B ⧸ NN)
    let K := FractionRing (B' ⧸ q)
    let _ := FractionRing.liftAlgebra (P ⧸ p) L
    let _ := FractionRing.liftAlgebra (B' ⧸ q) L
    have : FiniteDimensional K0 L :=
      Module.Finite.of_isLocalization (P ⧸ p) (B ⧸ NN) (nonZeroDivisors (P ⧸ p))
    obtain ⟨b, hb1, hb2⟩ := exists_residue_generator_inertia_lift NN p K0 L H q K
    refine ⟨b, hb1, fun d hd hdb => ?_⟩
    obtain ⟨h, hhNN, hx⟩ := hb2 d hd hdb
    have hτ : (h : N ≃ₐ[F] N)⁻¹ * d ∈ I := by
      rw [hI]
      intro x y hy
      have hy' : y = ((h : N ≃ₐ[F] N)⁻¹ * d) • x := Subtype.ext hy
      rw [hy', mul_smul]
      have h1 : (h : N ≃ₐ[F] N)⁻¹ • NN = NN := by rw [inv_smul_eq_iff, hhNN]
      have h2 : (h : N ≃ₐ[F] N)⁻¹ • (d • x - (h : N ≃ₐ[F] N) • x) ∈ NN := by
        rw [← h1]
        exact Ideal.smul_mem_pointwise_smul_iff.2 (hx x)
      rwa [smul_sub, inv_smul_smul] at h2
    have hd : d = (h : N ≃ₐ[F] N) * ((h : N ≃ₐ[F] N)⁻¹ * d) := by group
    rw [hd]
    exact H.mul_mem h.2 (hIH hτ)

  have hB'int : ∀ x : B', IsIntegral P x := fun x =>
    (isIntegral_algHom_iff B'.val Subtype.val_injective).1 (mem_integralClosureIn.1 x.2).1
  have hcc : ∀ J : Ideal B, (J.comap (algebraMap B' B)).comap (algebraMap P B') =
      J.comap (algebraMap P B) := by
    intro J
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hcomapP : ∀ τ : N ≃ₐ[F] N, (τ • NN).comap (algebraMap P B) = p := by
    intro τ
    ext a
    simp only [Ideal.mem_comap, p]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]
  have hnle : ∀ τ : N ≃ₐ[F] N, (τ • NN).comap (algebraMap B' B) ≠ q →
      ¬ (τ • NN).comap (algebraMap B' B) ≤ q := by
    intro τ hne hle
    obtain ⟨x, hxq, hxτ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
    have := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := P) hle ⟨hxq, hxτ⟩ (hB'int x)
    change ((τ • NN).comap (algebraMap B' B)).comap (algebraMap P B') <
      q.comap (algebraMap P B') at this
    rw [hcc, hcomapP] at this
    exact lt_irrefl _ this
  let S := Finset.univ.filter (fun τ : N ≃ₐ[F] N => (τ • NN).comap (algebraMap B' B) ≠ q)
  have hex : ∀ τ ∈ S, ∃ c : B', c ∈ (τ • NN).comap (algebraMap B' B) ∧ c ∉ q := by
    intro τ hτ
    have := hnle τ (Finset.mem_filter.1 hτ).2
    obtain ⟨c, hc1, hc2⟩ := SetLike.not_le_iff_exists.1 this
    exact ⟨c, hc1, hc2⟩
  choose! cf hcf using hex
  let c0 : B' := ∏ τ ∈ S, cf τ
  have hc0q : c0 ∉ q := by
    intro hmem
    obtain ⟨τ, hτ, hτq⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact (hcf τ hτ).2 hτq
  have hc0τ : ∀ τ ∈ S, c0 ∈ (τ • NN).comap (algebraMap B' B) := by
    intro τ hτ
    show (∏ τ ∈ S, cf τ) ∈ _
    rw [← Finset.mul_prod_erase S cf hτ]
    exact Ideal.mul_mem_right _ _ (hcf τ hτ).1
  obtain ⟨s, hsJ, hsq⟩ : ∃ s : P, algebraMap P B' s ∈ Ideal.span {c0} ⊔ q ∧
      algebraMap P B' s ∉ q := by
    have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := P)
      (le_sup_right : q ≤ Ideal.span {c0} ⊔ q)
      ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self c0), hc0q⟩ (hB'int c0)
    obtain ⟨s, hs1, hs2⟩ := SetLike.exists_of_lt hlt
    exact ⟨s, hs1, hs2⟩
  obtain ⟨w, r, hr, hwr⟩ := Ideal.mem_span_singleton_sup.1 hsJ
  let c : B' := w * c0
  have hcτ : ∀ τ ∈ S, c ∈ (τ • NN).comap (algebraMap B' B) :=
    fun τ hτ => Ideal.mul_mem_left _ _ (hc0τ τ hτ)
  have hcs : c - algebraMap P B' s ∈ q := by
    have : c - algebraMap P B' s = -r := by rw [← hwr]; ring
    rw [this]
    exact q.neg_mem_iff.2 hr

  let θ : B' := c * b
  let cB := algebraMap B' B c
  let bB := algebraMap B' B b
  let θB := algebraMap B' B θ
  let sB := algebraMap P B s
  have hsB : sB = algebraMap B' B (algebraMap P B' s) := IsScalarTower.algebraMap_apply P B' B s
  have hcsB : cB - sB ∈ NN := by
    have : algebraMap B' B (c - algebraMap P B' s) ∈ NN := hcs
    rwa [_root_.map_sub, ← hsB] at this
  have hcB : cB ∉ NN := by
    intro hmem
    apply hsq
    show algebraMap B' B (algebraMap P B' s) ∈ NN
    rw [← hsB]
    have := NN.sub_mem hmem hcsB
    simpa using this
  have hθB : θB ∉ NN := by
    have : θB = cB * bB := _root_.map_mul _ _ _
    rw [this]
    exact Ideal.IsPrime.mul_notMem inferInstance hcB hbNN
  have hθF : (θ : N) ∈ F' := (mem_integralClosureIn.1 θ.2).2
  have hfixθ : ∀ σ ∈ H, σ • θB = θB := fun σ hσ =>
    Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ _ hθF)
  have hθstar : ∀ σ : N ≃ₐ[F] N, σ • θB - θB ∈ NN → σ ∈ H := by
    intro σ hσ
    by_cases hcase : (σ⁻¹ • NN).comap (algebraMap B' B) = q
    · obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq B' B H (σ⁻¹ • NN) NN
        (by rw [Ideal.under_def, Ideal.under_def]; exact hcase)
      have hh' : NN = (h : N ≃ₐ[F] N) • σ⁻¹ • NN := hh
      let d := σ * (h : N ≃ₐ[F] N)⁻¹
      have hd : d • NN = NN := by
        show (σ * (h : N ≃ₐ[F] N)⁻¹) • NN = NN
        rw [mul_smul]
        conv_lhs => rw [hh']
        rw [inv_smul_smul, smul_inv_smul]
      have hσd : σ = d * (h : N ≃ₐ[F] N) := (inv_mul_cancel_right σ _).symm
      have hdθ : d • θB - θB ∈ NN := by
        have : σ • θB = d • θB := by rw [hσd, mul_smul, hfixθ _ h.2]
        rwa [← this]
      have hdc : d • cB - cB ∈ NN := by
        have h1 : d • (cB - sB) ∈ NN := by
          rw [← hd]
          exact Ideal.smul_mem_pointwise_smul_iff.2 hcsB
        rw [smul_sub, show d • sB = sB from smul_algebraMap d s] at h1
        have := NN.sub_mem h1 hcsB
        simpa using this
      have hdcB : d • cB ∉ NN := by
        intro hmem
        apply hcB
        have := NN.sub_mem hmem hdc
        simpa using this
      have hsplit : d • θB - θB = d • cB * (d • bB - bB) + (d • cB - cB) * bB := by
        have : θB = cB * bB := _root_.map_mul _ _ _
        rw [this, smul_mul']
        ring
      have h2 : d • cB * (d • bB - bB) ∈ NN := by
        have := NN.sub_mem hdθ (Ideal.mul_mem_right bB NN hdc)
        rwa [hsplit, add_sub_cancel_right] at this
      have h3 : d • bB - bB ∈ NN :=
        ((Ideal.IsPrime.mem_or_mem inferInstance h2).resolve_left hdcB)
      have hdH : d ∈ H := hb d hd h3
      rw [hσd]
      exact H.mul_mem hdH h.2
    · exfalso
      have hS : σ⁻¹ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcase⟩
      have h1 : cB ∈ σ⁻¹ • NN := hcτ _ hS
      have h2 : σ • cB ∈ NN := by
        have := (Ideal.smul_mem_pointwise_smul_iff (a := σ)).2 h1
        rwa [smul_inv_smul] at this
      have h3 : σ • θB ∈ NN := by
        have : θB = cB * bB := _root_.map_mul _ _ _
        rw [this, smul_mul']
        exact Ideal.mul_mem_right _ _ h2
      apply hθB
      have := NN.sub_mem h3 hσ
      simpa using this

  let θN : N := (θ : N)
  have hθi : IsIntegral P θN := (mem_integralClosureIn.1 θ.2).1
  have hθ' : ∀ σ : N ≃ₐ[F] N, σ • θB - θB ∈ NN → σ (θB : N) = θB := by
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff F' σ).1 (hθstar σ hσ) _ hθF
  have hgen : IntermediateField.adjoin F {θN} = F' := by
    apply le_antisymm (IntermediateField.adjoin_simple_le_iff.2 hθF)
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin F {θN}),
      IntermediateField.le_iff_le]
    intro σ hσ
    apply hθstar σ
    have : σ θN = θN := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ _
      (IntermediateField.mem_adjoin_simple_self F θN)
    have h0 : σ • θB = θB := Subtype.ext this
    rw [h0, sub_self]
    exact NN.zero_mem
  obtain ⟨z, hzNN, hz⟩ := exists_notMem_prime_eq_derivative_minpoly NN θB hθ'
  let g := minpoly P θN
  have hgF : minpoly F θN = g.map (algebraMap P F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hθi
  have hδN : aeval θN (derivative g) = aeval θN (derivative (minpoly F θN)) := by
    rw [hgF, derivative_map, aeval_map_algebraMap]
  have hval : ∀ f : P[X], ((aeval θ f : B') : N) = aeval θN f :=
    fun f => (aeval_algHom_apply B'.val θ f).symm
  have hg : aeval θ g = 0 := Subtype.ext (by rw [hval, minpoly.aeval]; rfl)
  have hδ : aeval θ (derivative g) ∉ q := by
    intro hmem
    apply hzNN
    have : algebraMap B' B (aeval θ (derivative g)) = z :=
      Subtype.ext (by rw [integralClosureAlgebraOverIntermediate_algebraMap_val, hval, hδN, hz]; rfl)
    rw [← this]
    exact hmem
  have hcond : ∀ a : B', aeval θ (derivative g) * a ∈ Algebra.adjoin P {θ} := by
    intro a
    have h1 := derivative_minpoly_mul_mem_algebraAdjoin F' θN hθF hθi hgen (a : N) (mem_integralClosureIn.1 a.2).2
      (mem_integralClosureIn.1 a.2).1
    rw [← hδN, ← hval] at h1
    have h2 : Algebra.adjoin P {θN} = (Algebra.adjoin P {θ}).map B'.val := by
      rw [AlgHom.map_adjoin_singleton]
      rfl
    rw [h2] at h1
    obtain ⟨w', hw', hw'e⟩ := Subalgebra.mem_map.1 h1
    have : w' = aeval θ (derivative g) * a := Subtype.ext hw'e
    rwa [← this]
  exact formallyUnramified_localization_of_monogenic q θ g hg hδ hcond

end

end Foliation.Algebra
