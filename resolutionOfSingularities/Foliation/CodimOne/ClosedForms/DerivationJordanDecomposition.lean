import Foliation.CodimOne.ClosedForms.PowerSeriesAdic
namespace Foliation.CodimOne.ClosedForms end Foliation.CodimOne.ClosedForms

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.ClosedForms.PowerSeriesAdic

attribute [local instance] finiteDimensional_quot_maximalIdeal_pow

section Main

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

noncomputable def _root_.Foliation.CodimOne.ClosedForms.inducedEndQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ) : Module.End K (MvPowerSeries σ K ⧸ 𝔪 ^ n) :=
  inducedQuotEnd (𝔪 ^ n) X₀.toLinearMap (derivation_apply_mem_maximalIdeal_pow X₀ hX n)

theorem _root_.Foliation.CodimOne.ClosedForms.inducedEndQuotPow_mk (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ)
    (f : MvPowerSeries σ K) : inducedEndQuotPow X₀ hX n (mkQuotPow K σ n f) = mkQuotPow K σ n (X₀ f) :=
  inducedQuotEnd_mk _ _ _ f

theorem _root_.Foliation.CodimOne.ClosedForms.mkQuotPow_mul (n : ℕ) (f g : MvPowerSeries σ K) : mkQuotPow K σ n (f * g) = mkQuotPow K σ n f * mkQuotPow K σ n g :=
  map_mul (Ideal.Quotient.mk (𝔪 ^ n)) f g

theorem _root_.Foliation.CodimOne.ClosedForms.inducedEndQuotPow_leibniz (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ)
    (a b : MvPowerSeries σ K ⧸ 𝔪 ^ n) : inducedEndQuotPow X₀ hX n (a * b) = inducedEndQuotPow X₀ hX n a * b + a * inducedEndQuotPow X₀ hX n b := by
  obtain ⟨f, rfl⟩ := mkQuotPow_surjective (K := K) (σ := σ) n a
  obtain ⟨g, rfl⟩ := mkQuotPow_surjective (K := K) (σ := σ) n b
  rw [← mkQuotPow_mul, inducedEndQuotPow_mk, inducedEndQuotPow_mk, inducedEndQuotPow_mk, X₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, mkQuotPow_mul, mkQuotPow_mul,
    add_comm, mul_comm (mkQuotPow K σ n g)]

noncomputable abbrev _root_.Foliation.CodimOne.ClosedForms.quotPowSuccProj (n : ℕ) : (MvPowerSeries σ K ⧸ 𝔪 ^ (n + 1)) →ₗ[K] (MvPowerSeries σ K ⧸ 𝔪 ^ n) :=
  (Submodule.factor (Ideal.pow_le_pow_right (Nat.le_succ n) : 𝔪 ^ (n + 1) ≤ 𝔪 ^ n)).restrictScalars K

theorem _root_.Foliation.CodimOne.ClosedForms.quotPowSuccProj_mk (n : ℕ) (f : MvPowerSeries σ K) : quotPowSuccProj (K := K) (σ := σ) n (mkQuotPow K σ (n + 1) f) = mkQuotPow K σ n f :=
  rfl

theorem _root_.Foliation.CodimOne.ClosedForms.quotPowSuccProj_surjective (n : ℕ) : Function.Surjective (quotPowSuccProj (K := K) (σ := σ) n) := by
  intro q
  obtain ⟨f, rfl⟩ := mkQuotPow_surjective (K := K) (σ := σ) n q
  exact ⟨mkQuotPow K σ (n + 1) f, rfl⟩

theorem _root_.Foliation.CodimOne.ClosedForms.quotPowSuccProj_comp_inducedEndQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ) :
    quotPowSuccProj n ∘ₗ inducedEndQuotPow X₀ hX (n + 1) = inducedEndQuotPow X₀ hX n ∘ₗ quotPowSuccProj n := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨f, rfl⟩ := mkQuotPow_surjective (K := K) (σ := σ) (n + 1) q
  simp only [LinearMap.comp_apply, inducedEndQuotPow_mk, quotPowSuccProj_mk]

variable [IsAlgClosed K] [CharZero K]

theorem _root_.Foliation.CodimOne.ClosedForms.exists_semisimplePart_inducedEndQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ) :
    ∃ s : Module.End K (MvPowerSeries σ K ⧸ 𝔪 ^ n), s ∈ Algebra.adjoin K {inducedEndQuotPow X₀ hX n} ∧ s.IsSemisimple ∧
      IsNilpotent (inducedEndQuotPow X₀ hX n - s) ∧ Commute s (inducedEndQuotPow X₀ hX n - s) :=
  SemisimplePartDerivation.exists_jordanChevalley_mem_adjoin _

noncomputable def _root_.Foliation.CodimOne.ClosedForms.semisimplePartQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪)
    (n : ℕ) : Module.End K (MvPowerSeries σ K ⧸ 𝔪 ^ n) := (exists_semisimplePart_inducedEndQuotPow X₀ hX n).choose

theorem _root_.Foliation.CodimOne.ClosedForms.semisimplePartQuotPow_spec (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ) :
    semisimplePartQuotPow X₀ hX n ∈ Algebra.adjoin K {inducedEndQuotPow X₀ hX n} ∧ (semisimplePartQuotPow X₀ hX n).IsSemisimple ∧
                         IsNilpotent (inducedEndQuotPow X₀ hX n - semisimplePartQuotPow X₀ hX n) ∧ Commute (semisimplePartQuotPow X₀ hX n) (inducedEndQuotPow X₀ hX n - semisimplePartQuotPow X₀ hX n) :=
  (exists_semisimplePart_inducedEndQuotPow X₀ hX n).choose_spec

theorem _root_.Foliation.CodimOne.ClosedForms.quotPowSuccProj_comp_semisimplePartQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ) :
    quotPowSuccProj n ∘ₗ semisimplePartQuotPow X₀ hX (n + 1) = semisimplePartQuotPow X₀ hX n ∘ₗ quotPowSuccProj n := by
  obtain ⟨h1, h2, h3, h4⟩ := semisimplePartQuotPow_spec X₀ hX (n + 1)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨p, hp⟩ := h1
  have hint := SemisimplePartDerivation.comp_aeval_eq_aeval_comp (quotPowSuccProj n) _ _ (quotPowSuccProj_comp_inducedEndQuotPow X₀ hX n) p
  rw [show (Polynomial.aeval (R := K) (inducedEndQuotPow X₀ hX (n + 1))) p = semisimplePartQuotPow X₀ hX (n + 1) from hp] at hint
  set s' := Polynomial.aeval (inducedEndQuotPow X₀ hX n) p
  have hss : s'.IsSemisimple := SemisimplePartDerivation.isSemisimple_of_surjective_semiconj (quotPowSuccProj n) (quotPowSuccProj_surjective n) _ _ hint h2
  have hnil : IsNilpotent (inducedEndQuotPow X₀ hX n - s') := by
    refine SemisimplePartDerivation.isNilpotent_of_surjective_semiconj (quotPowSuccProj n) (quotPowSuccProj_surjective n) (inducedEndQuotPow X₀ hX (n + 1) - semisimplePartQuotPow X₀ hX (n + 1)) _ ?_ h3
    rw [LinearMap.comp_sub, LinearMap.sub_comp, quotPowSuccProj_comp_inducedEndQuotPow, hint]
  have hcomm : Commute s' (inducedEndQuotPow X₀ hX n - s') := by
    have : Commute (inducedEndQuotPow X₀ hX n) s' := Algebra.commute_of_mem_adjoin_self
      (by rw [Algebra.adjoin_singleton_eq_range_aeval K]; exact ⟨p, rfl⟩)
    exact this.symm.sub_right (Commute.refl s')
  obtain ⟨-, g2, g3, g4⟩ := semisimplePartQuotPow_spec X₀ hX n
  rw [hint, SemisimplePartDerivation.semisimple_unique_of_isNilpotent_sub _ _ _ hss hnil hcomm g2 g3 g4]

theorem _root_.Foliation.CodimOne.ClosedForms.exists_rightInverse_mkQuotPow (n : ℕ) : ∃ sec : (MvPowerSeries σ K ⧸ 𝔪 ^ n) →ₗ[K] MvPowerSeries σ K,
    mkQuotPow K σ n ∘ₗ sec = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr (mkQuotPow_surjective n))

theorem _root_.Foliation.CodimOne.ClosedForms.exists_linearMap_mk_eq_semisimplePartQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) :
    ∃ Φ : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K,
      ∀ n f, mkQuotPow K σ n (Φ f) = semisimplePartQuotPow X₀ hX n (mkQuotPow K σ n f) := by
  choose sec hsec using fun n => exists_rightInverse_mkQuotPow (K := K) (σ := σ) n
  have hsec' : ∀ n q, mkQuotPow K σ n (sec n q) = q := fun n q => LinearMap.congr_fun (hsec n) q
  let φ : ℕ → MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K := fun n => sec n ∘ₗ semisimplePartQuotPow X₀ hX n ∘ₗ mkQuotPow K σ n
  have hφ : ∀ n f, mkQuotPow K σ n (φ n f) = semisimplePartQuotPow X₀ hX n (mkQuotPow K σ n f) := fun n f => hsec' n _
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_limit_of_succ_sub_mem_pow φ (fun n f => by
    rw [← mkQuotPow_eq_iff, hφ, ← quotPowSuccProj_mk, hφ]
    have := LinearMap.congr_fun (quotPowSuccProj_comp_semisimplePartQuotPow X₀ hX n) (mkQuotPow K σ (n + 1) f)
    simp only [LinearMap.comp_apply, quotPowSuccProj_mk] at this
    exact this)
  refine ⟨Φ, fun n f => ?_⟩
  rw [← hφ, mkQuotPow_eq_iff]
  exact hΦ n f

theorem _root_.Foliation.CodimOne.ClosedForms.exists_derivation_mk_eq_semisimplePartQuotPow (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) :
    ∃ Sd : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
      ∀ n f, mkQuotPow K σ n (Sd f) = semisimplePartQuotPow X₀ hX n (mkQuotPow K σ n f) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_mk_eq_semisimplePartQuotPow X₀ hX
  have hL : ∀ a b, Φ (a * b) = a • Φ b + b • Φ a := by
    intro a b
    refine eq_of_forall_sub_mem_pow fun n => ?_
    rw [← mkQuotPow_eq_iff, hΦ, mkQuotPow_mul, smul_eq_mul, smul_eq_mul, map_add, mkQuotPow_mul, mkQuotPow_mul, hΦ, hΦ]
    obtain ⟨-, h2, h3, h4⟩ := semisimplePartQuotPow_spec X₀ hX n
    rw [SemisimplePartDerivation.semisimple_leibniz_of_isNilpotent_sub (inducedEndQuotPow X₀ hX n) (semisimplePartQuotPow X₀ hX n) (inducedEndQuotPow_leibniz X₀ hX n) h2 h3
      ((h4.add_right (Commute.refl _)).symm |> fun h => by rwa [sub_add_cancel] at h)]
    ring
  exact ⟨Derivation.mk' Φ hL, hΦ⟩

theorem _root_.Foliation.CodimOne.ClosedForms.exists_isAdicJordanDecomposition_lie_eq_zero (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hX : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) :
    ∃ S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
      IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap ∧ ⁅S, N⁆ = 0 := by
  obtain ⟨Sd, hSd⟩ := exists_derivation_mk_eq_semisimplePartQuotPow X₀ hX
  refine ⟨Sd, X₀ - Sd, ⟨?_, fun n => ?_⟩, ?_⟩
  · ext f; simp
  · obtain ⟨-, h2, h3, h4⟩ := semisimplePartQuotPow_spec X₀ hX n
    refine ⟨inducedEndQuotPow X₀ hX n, semisimplePartQuotPow X₀ hX n, inducedEndQuotPow X₀ hX n - semisimplePartQuotPow X₀ hX n, fun f => inducedEndQuotPow_mk X₀ hX n f,
      fun f => (hSd n f).symm, fun f => ?_, by abel, h2, h3, h4⟩
    show (inducedEndQuotPow X₀ hX n - semisimplePartQuotPow X₀ hX n) (mkQuotPow K σ n f) = mkQuotPow K σ n ((X₀ - Sd) f)
    rw [LinearMap.sub_apply, inducedEndQuotPow_mk, ← hSd, Derivation.sub_apply, map_sub]
  · refine Derivation.ext fun f => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply]
    refine eq_zero_of_forall_mem_pow fun n => ?_
    rw [← Submodule.Quotient.mk_eq_zero]
    show mkQuotPow K σ n (Sd ((X₀ - Sd) f) - (X₀ - Sd) (Sd f)) = 0
    obtain ⟨-, -, -, h4⟩ := semisimplePartQuotPow_spec X₀ hX n
    have e1 : ∀ g, mkQuotPow K σ n ((X₀ - Sd) g) = (inducedEndQuotPow X₀ hX n - semisimplePartQuotPow X₀ hX n) (mkQuotPow K σ n g) := by
      intro g
      rw [Derivation.sub_apply, map_sub, hSd, LinearMap.sub_apply, inducedEndQuotPow_mk]
    rw [map_sub, hSd, e1, e1, hSd, ← Module.End.mul_apply, ← Module.End.mul_apply, h4.eq, sub_self]

theorem _root_.Foliation.CodimOne.ClosedForms.isAdicJordanDecomposition_unique (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (S N S' N' : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K)
    (h : IsAdicJordanDecomposition K X₀.toLinearMap S N) (h' : IsAdicJordanDecomposition K X₀.toLinearMap S' N') : S = S' ∧ N = N' := by
  have hS : S = S' := by
    refine LinearMap.ext fun f => ?_
    refine eq_of_forall_sub_mem_pow fun n => ?_
    obtain ⟨τX, τS, τN, hX, hS, hN, e, hss, hnil, hc⟩ := h.2 n
    obtain ⟨τX', τS', τN', hX', hS', hN', e', hss', hnil', hc'⟩ := h'.2 n
    have hXX : τX = τX' := inducesOnQuotient_unique _ _ _ _ hX hX'
    have : τS = τS' := by
      refine SemisimplePartDerivation.semisimple_unique_of_isNilpotent_sub τX τS τS' hss (by rw [e, add_sub_cancel_left]; exact hnil)
        (by rw [e, add_sub_cancel_left]; exact hc) hss' (by rw [hXX, e', add_sub_cancel_left]; exact hnil')
        (by rw [hXX, e', add_sub_cancel_left]; exact hc')
    rw [← mkQuotPow_eq_iff]
    show Submodule.Quotient.mk (S f) = Submodule.Quotient.mk (S' f)
    rw [← hS f, ← hS' f, this]
  refine ⟨hS, ?_⟩
  have e1 := h.1
  have e2 := h'.1
  rw [e1, hS] at e2
  exact add_left_cancel e2

theorem _root_.Foliation.CodimOne.ClosedForms.isAdicJordanDecomposition_semisimple_mem_of_isAdicClosed (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hJ : IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap) (W : Submodule K (MvPowerSeries σ K))
    (hW : IsAdicClosed K σ W) (hXW : ∀ f ∈ W, X₀ f ∈ W) : ∀ f ∈ W, S f ∈ W := by
  intro f hf
  refine hW (S f) fun n => ?_
  obtain ⟨τX, τS, τN, hX, hS, hN, e, hss, hnil, hc⟩ := hJ.2 n
  have hadj : τS ∈ Algebra.adjoin K {τX} :=
    SemisimplePartDerivation.semisimple_mem_adjoin_of_isNilpotent_sub τX τS hss (by rw [e, add_sub_cancel_left]; exact hnil)
      (by rw [e, add_sub_cancel_left]; exact hc)
  have hstab : ∀ y ∈ W.map (mkQuotPow K σ n), τX y ∈ W.map (mkQuotPow K σ n) := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨X₀ g, hXW g hg, ?_⟩
    exact (hX g).symm
  obtain ⟨g, hg, hg'⟩ := SemisimplePartDerivation.apply_mem_of_mem_adjoin_of_mapsTo τX τS hadj _ hstab (mkQuotPow K σ n f) ⟨f, hf, rfl⟩
  refine ⟨g, hg, ?_⟩
  have : S f - g ∈ 𝔪 ^ n := by
    rw [← mkQuotPow_eq_iff]
    exact (hS f).symm.trans hg'.symm
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact this

end Main

theorem _root_.Foliation.CodimOne.ClosedForms.exists_unique_isAdicJordanDecomposition_and_mem_of_isAdicClosed (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] [IsAlgClosed K] [CharZero K]
    (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hX : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), X₀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    ((∃ S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap ∧ ⁅S, N⁆ = 0) ∧
      ∀ S N S' N' : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K,
        IsAdicJordanDecomposition K X₀.toLinearMap S N → IsAdicJordanDecomposition K X₀.toLinearMap S' N' → S = S' ∧ N = N') ∧
    (∀ S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
      IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap →
      (∀ W : Submodule K (MvPowerSeries σ K), IsAdicClosed K σ W → (∀ f ∈ W, X₀ f ∈ W) → ∀ f ∈ W, S f ∈ W)) :=
  ⟨⟨exists_isAdicJordanDecomposition_lie_eq_zero X₀ hX, fun S N S' N' h h' => isAdicJordanDecomposition_unique X₀ S N S' N' h h'⟩,
    fun S N hJ W hW hXW => isAdicJordanDecomposition_semisimple_mem_of_isAdicClosed X₀ S N hJ W hW hXW⟩

end Foliation.CodimOne.ClosedForms.PowerSeriesAdic
