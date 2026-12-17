import Foliation.Curves.Local.Derivations.HenselizationNoetherian
import Foliation.Curves.Local.Derivations.PowerSeriesKillVars
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

namespace HenselizationInPolynomialRegularLocal

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω] [CharZero k]

theorem henselizationIn_adjoinVars_isRegularLocalRing (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (κ : IntermediateField k Ω) (n : ℕ) (z : Fin n → Ω) (hκ : ∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1)
    (hind : AlgebraicIndependent κ z) (hz : ∀ i, ‖z i‖ < 1)
    (hUP : IsHenselizationOf (adjoinVars κ z) (henselizationIn k (adjoinVars κ z : Set Ω))) :
    IsNoetherianRing (henselizationIn k (adjoinVars κ z : Set Ω)) ∧
    IsLocalRing (henselizationIn k (adjoinVars κ z : Set Ω)) ∧
    IsRegularLocalRing (henselizationIn k (adjoinVars κ z : Set Ω)) ∧
    (∀ s : henselizationIn k (adjoinVars κ z : Set Ω), ‖(s : Ω)‖ < 1 ↔
      s ∈ Ideal.span {s' : henselizationIn k (adjoinVars κ z : Set Ω) | ∃ i, (s' : Ω) = z i}) ∧
    ringKrullDim (henselizationIn k (adjoinVars κ z : Set Ω)) = ((n : ℕ) : WithBot ℕ∞) ∧
    IsIntegrallyClosed (henselizationIn k (adjoinVars κ z : Set Ω)) ∧
    ∀ h ∈ henselizationIn k (adjoinVars κ z : Set Ω), ∃ c ∈ κ, ‖h - c‖ < 1 := by
  classical
  set H := henselizationIn k (adjoinVars κ z : Set Ω) with hHdef
  have hS := norm_le_one_of_mem_adjoinVars hκ hz
  have hSn := isIntegrallyClosed_adjoinVars hind
  obtain ⟨hSH, hHens, hUP'⟩ := hUP
  have : HenselianLocalRing (MvPowerSeries (Fin n) κ) := mvPowerSeries_henselian (Fin n) κ
  obtain ⟨ψ, ⟨-, hψS⟩, -⟩ := hUP' (MvPowerSeries (Fin n) κ) (toMvPowerSeries hind) (toMvPowerSeries_isLocal hind hκ hz)
  have hψ : ∀ (Q : MvPolynomial (Fin n) κ) (x : H), (x : Ω) = MvPolynomial.aeval z Q →
      ψ x = (Q : MvPowerSeries (Fin n) κ) := by
    intro Q x hx
    rw [hψS ⟨_, aeval_mem_adjoinVars Q⟩ x hx.symm, toMvPowerSeries_aeval]
  have hdl : IsDominatedLocalSubring H := hHens.1
  have hLR : IsLocalRing H := isLocalRing_of_isDominatedLocalSubring hdl
  have hSH' : adjoinVars κ z ≤ H := hSH
  set evH := evalVars H hSH' with hevH
  have hcomp : ∀ Q, (ψ : H →+* MvPowerSeries (Fin n) κ) (evH Q) = (Q : MvPowerSeries (Fin n) κ) :=
    fun Q => hψ Q _ rfl
  have hres : ∀ a : H, ∃ c : κ, a - evH (MvPolynomial.C c) ∈ varIdeal evH := by
    intro a
    obtain ⟨η, hη, hx⟩ := henselizationIn_le_normalFormSubalgebra hac htriv1 (adjoinVars κ z) hS hSn a.2
    have hAH := adjoinLocalization_le_of_isDominatedHenselianSubring hκ hz hη hSH' hHens
    obtain ⟨c, hc⟩ := exists_const_sub_mem_varIdeal_adjoinLocalization hκ hz hη ⟨a, hx⟩
    refine ⟨c, ?_⟩
    have e1 : Subalgebra.inclusion hAH (⟨a, hx⟩ - evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c)) =
        a - evH (MvPolynomial.C c) := Subtype.ext rfl
    rw [← e1]
    exact map_varIdeal_le (adjoinVars_le_adjoinLocalization η) hAH (Ideal.mem_map_of_mem _ hc)
  have hJn : ∀ a : H, a ∈ varIdeal evH → ‖(a : Ω)‖ < 1 := fun a ha =>
    norm_lt_one_of_mem_varIdeal hκ hz hSH' hdl.1 ha
  have hmem : ∀ a : H, ‖(a : Ω)‖ < 1 ↔ a ∈ varIdeal evH := by
    intro a
    refine ⟨fun ha => ?_, hJn a⟩
    obtain ⟨c, hc⟩ := hres a
    by_cases hc0 : (c : Ω) = 0
    · have : evH (MvPolynomial.C c) = 0 := Subtype.ext (by rw [hevH, coe_evalVars_C, hc0]; rfl)
      rw [this, sub_zero] at hc; exact hc
    · exfalso
      have h1 := hJn _ hc
      rw [Subalgebra.coe_sub, hevH, coe_evalVars_C] at h1
      have := norm_eq_one_of_norm_sub_lt_one h1 (hκ _ c.2 hc0)
      rw [this] at ha; exact lt_irrefl _ ha
  have hmax : IsLocalRing.maximalIdeal H = varIdeal evH := by
    ext a; rw [mem_maximalIdeal_iff_norm_lt_one hdl a, hmem]
  have hnoeth : IsNoetherianRing H := by
    refine isNoetherianRing_of_locally_pure (ψ : H →+* MvPowerSeries (Fin n) κ) fun s => ?_
    obtain ⟨η, hη, hsη⟩ := exists_henselRoot_adjoinLocalization_of_finset hκ hz hac htriv1 hSn (s.image Subtype.val)
      (by intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact y.2)
    have hAH := adjoinLocalization_le_of_isDominatedHenselianSubring hκ hz hη hSH' hHens
    have := isNoetherianRing_adjoinLocalization hκ hz hη.1
    have := isLocalRing_of_isDominatedLocalSubring (isDominatedLocalSubring_adjoinLocalization hκ hz hη.1)
    refine ⟨adjoinLocalization (adjoinVars κ z) η, inferInstance, (Subalgebra.inclusion hAH).toRingHom, ?_, ?_⟩
    · intro x hx
      exact ⟨⟨x, hsη _ (Finset.mem_image_of_mem _ hx)⟩, Subtype.ext rfl⟩
    · intro I a ha
      exact mem_of_map_mem_map_ideal (ev := evalVars _ (adjoinVars_le_adjoinLocalization η)) (exists_const_sub_mem_varIdeal_adjoinLocalization hκ hz hη)
        (fun Q => hψ Q _ rfl) (varIdeal_ne_top hκ hz _ (isDominatedLocalSubring_adjoinLocalization hκ hz hη.1).1) I a ha
  have hdim_ge : ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim H :=
    le_ringKrullDim_of_map_eq_X (ψ : H →+* MvPowerSeries (Fin n) κ) (fun i => evH (MvPolynomial.X i))
      (fun i => by rw [hcomp, MvPolynomial.coe_X])
  have hspan : (IsLocalRing.maximalIdeal H).spanFinrank ≤ n := by
    rw [hmax, varIdeal]
    have h1 := Submodule.spanFinrank_span_le_encard (R := H)
      (Set.range fun i => evH (MvPolynomial.X i))
    have h2 : (Set.range fun i => evH (MvPolynomial.X i)).encard ≤ n := by
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simp [Set.encard_univ]
    exact_mod_cast h1.trans h2
  have hdim_le : ringKrullDim H ≤ n :=
    (ringKrullDim_le_spanFinrank_maximalIdeal H).trans (by exact_mod_cast hspan)
  have hdim : ringKrullDim H = n := le_antisymm hdim_le hdim_ge
  have hreg : IsRegularLocalRing H :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le H (by rw [hdim]; exact_mod_cast hspan)
  refine ⟨hnoeth, hLR, hreg, fun s => ?_, hdim, Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing H,
    fun x hx => ?_⟩
  · rw [hmem s]
    have : {s' : H | ∃ i, (s' : Ω) = z i} = Set.range fun i => evH (MvPolynomial.X i) := by
      ext s'
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext (by rw [hevH, coe_evalVars_X, hi])⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, by rw [hevH, coe_evalVars_X]⟩
    rw [this]; rfl
  · obtain ⟨c, hc⟩ := hres ⟨x, hx⟩
    refine ⟨c, c.2, ?_⟩
    have := hJn _ hc
    rwa [Subalgebra.coe_sub, hevH, coe_evalVars_C] at this

end HenselizationInPolynomialRegularLocal

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem henselizationIn_adjoin_isRegularLocalRing (K : IntermediateField k Ω) (hE2a : HenselizationInIsHenselizationOfNormal K) : HenselizationInPolynomialRegularLocal K := by
  intro h κ n z hκ hind hz
  have : CharZero k := h.1
  have : IsUltrametricDist Ω := h.2.1
  rw [← HenselizationInPolynomialRegularLocal.henselizationIn_adjoinVars]
  exact HenselizationInPolynomialRegularLocal.henselizationIn_adjoinVars_isRegularLocalRing h.2.2.isAlgClosed h.2.2.norm_algebraMap_eq_one κ n z hκ hind hz
    (hE2a h _ (HenselizationInPolynomialRegularLocal.norm_le_one_of_mem_adjoinVars hκ hz) (HenselizationInPolynomialRegularLocal.isIntegrallyClosed_adjoinVars hind))

end

end Foliation.Curves.Local.Derivations
