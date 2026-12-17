import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
import Desingularization.LogResolution.ThickLocalUniformization.MaximalIdealPowerApproximation
open MvPolynomial IsLocalRing

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ : Subfield Ω} {R : Subring Ω}

omit [IsUltrametricDist Ω] in
theorem isUnit_iff_norm_eq_one (hR : IsValuationLocal R) (x : R) : IsUnit x ↔ ‖(x : Ω)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : R) : Ω)‖ * ‖((↑u⁻¹ : R) : Ω)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
    have h2 := hR.le _ (u : R).2
    have h3 := hR.le _ (↑u⁻¹ : R).2
    nlinarith [norm_nonneg ((u : R) : Ω), norm_nonneg ((↑u⁻¹ : R) : Ω)]
  · intro h
    have h0 : (x : Ω) ≠ 0 := by rintro h0; simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨_, hR.inv x x.2 h⟩ (Subtype.ext (by simp [h0]))

theorem isLocalRing_of_isValuationLocal (hR : IsValuationLocal R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases (hR.le x x.2).eq_or_lt with h | h
    · exact Or.inl ((isUnit_iff_norm_eq_one hR x).2 h)
    · exact Or.inr ((isUnit_iff_norm_eq_one hR _).2 (norm_eq_one_of_norm_sub_lt_one (x := 1) norm_one (by simpa using h)))

theorem maximalIdeal_eq_normLtOneIdeal (hR : IsValuationLocal R) : haveI := isLocalRing_of_isValuationLocal hR; maximalIdeal R = normLtOneIdeal R := by
  haveI := isLocalRing_of_isValuationLocal hR
  ext x
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one hR, mem_normLtOneIdeal_iff hR.le]
  exact ⟨fun h => lt_of_le_of_ne (hR.le x x.2) h, fun h => h.ne⟩

variable [CompleteSpace Ω] [IsAlgClosed Ω] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)

theorem tsum_mvPowerSeries_mem (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) (χ : κ →+* Ω) (hχ : ∀ c, χ c ∈ henselValues κ R)
    (hl : IsSmallTwistWithin t (henselValues κ R) χ) {N : ℕ} (z : Fin N → Ω) (hz : ∀ i, z i ∈ henselValues κ R) (hs : ∀ i, ‖z i‖ < 1)
    (ψ : MvPowerSeries (Fin N) κ) : ∑' d : Fin N →₀ ℕ, χ (ψ d) * ∏ i, z i ^ d i ∈ henselValues κ R := by
  let B := MvPolynomial (ULift.{u} (Fin N)) κ
  let π : B →+* Ω := eval₂Hom χ fun i => z i.down
  have hC : ∀ c, π (C c) = χ c := fun c => eval₂Hom_C _ _ c
  have hX : ∀ i, π (X i) = z i.down := fun i => eval₂Hom_X' _ _ i
  have hπ : ∀ b, π b ∈ subring κ R h := fun b => by
    induction b using MvPolynomial.induction_on with
    | C c => rw [hC]; exact hχ c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha => rw [map_mul]; exact mul_mem ha (by rw [hX]; exact hz i.down)
  have hS : ∀ x ∈ subring κ R h, ‖x‖ ≤ 1 := fun x hx => (norm_le_one_and_exists_close_of_mem hR hx).1
  let J : Ideal B := (normLtOneIdeal (subring κ R h)).comap (π.codRestrict _ hπ)
  have hJ : ∀ b, b ∈ J ↔ ‖π b‖ < 1 := fun b => mem_normLtOneIdeal_iff hS _
  have hf := isPresentedFunctionWithResidue_tsum (F := Ω) (I := J) t (fun i ρ => ρ (X ⟨i⟩)) (fun i => X ⟨i⟩)
    (fun i => (hJ _).2 (by rw [hX]; exact hs i)) (fun i => (henselValues.closedUnderRingOperations κ J).1 _) ψ
  have hc : π.comp (algebraMap κ B) = χ := RingHom.ext hC
  have := apply_mem_of_isPresentedFunctionWithResidue t hR h hf π hπ (fun b hb => (hJ b).1 hb) (hc ▸ hl)
  simp only [hX] at this
  exact (show _ = _ from tsum_congr fun d => congrArg (· * _) (hC _)) ▸ this

theorem sub_div_mem_of_isPresentedFunctionWithResidue (hR : IsValuationLocal R) (h : κ.toSubring ≤ R) {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue κ I f a₀) (π : A →+* Ω) (hπ : ∀ z, π z ∈ henselValues κ R) (hI : ∀ z ∈ I, ‖π z‖ < 1)
    (hl : IsSmallTwistWithin t (henselValues κ R) (π.comp (algebraMap κ A))) (μ : Ω) (hμ : ∀ z ∈ I, π z / μ ∈ henselValues κ R) :
    (f π - π a₀) / μ ∈ henselValues κ R := by
  classical
  let S := subring κ R h
  have hS : IsValuationLocal S := isValuationLocal_subring hR h
  haveI := isLocalRing_of_isValuationLocal hS
  have hA : IsAdmissible I π := ⟨fun a => (norm_le_one_and_exists_close_of_mem hR.le (hπ a)).1, hI⟩
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨y, hy, hyu⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hA
  have hyS : ∀ a, y a ∈ S := fun a => by
    have h1 : IsPresentedFunctionWithResidue κ I (fun ρ : A →+* Ω => if hρ : IsAdmissible I ρ then (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P ρ hρ).exists.choose a else 0) (P.y₀ a) :=
      ⟨P, X (Sum.inl a), by simp, fun ρ hρ y' hy' => by
        simp only [dif_pos hρ, eval₂_X, Sum.elim_inl]
        rw [(UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P ρ hρ).unique (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P ρ hρ).exists.choose_spec hy']⟩
    have h2 := apply_mem_of_isPresentedFunctionWithResidue t hR.le h h1 π hπ hI hl
    simp only [dif_pos hA] at h2
    rwa [hyu _ (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hA).exists.choose_spec] at h2
  let ι : A →+* S := π.codRestrict S hπ
  let χ := π.comp (algebraMap κ A)
  let ev : ∀ l, MvPowerSeries (Fin (P.n l)) κ →+* S := fun l =>
    (evalSeriesHom χ (fun _ => hA.1 _) (fun i => y (P.arg l i)) (norm_solution_seriesArgument_lt_one hA hy l)).codRestrict S fun ψ =>
      tsum_mvPowerSeries_mem t hR.le h χ (fun _ => hπ _) hl _ (fun i => hyS _) (norm_solution_seriesArgument_lt_one hA hy l) ψ
  let w : Fin P.m → S := fun a => ⟨y a, hyS a⟩ - ι (P.y₀ a)
  let M : Ideal S :=
    { carrier := {x | (x : Ω) / μ ∈ S}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        show ((a + b : S) : Ω) / μ ∈ S
        rw [Subring.coe_add, add_div]; exact add_mem ha hb
      smul_mem' := fun c a ha => by
        show ((c * a : S) : Ω) / μ ∈ S
        rw [Subring.coe_mul, mul_div_assoc]; exact mul_mem c.2 ha }
  have hM : ∀ a ∈ I, ι a ∈ M := fun a ha => hμ a ha
  let W : Ideal S := Ideal.span (Set.range w)
  have hwW : ∀ a, w a ∈ W := fun a => Ideal.subset_span ⟨a, rfl⟩
  have hC : ∀ l c, ev l (MvPowerSeries.C c) = ι (algebraMap κ A c) := fun l c => Subtype.ext (evalSeriesHom_C _ _ _ _ c)
  have hX : ∀ l i, ev l (MvPowerSeries.X i) = ι (P.y₀ (P.arg l i)) + w (P.arg l i) := fun l i => by
    apply Subtype.ext; simp only [w, add_sub_cancel]; exact evalSeriesHom_X _ _ _ _ i
  have hval : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) A,
      ((eval₂ ι (Sum.elim (fun a => ι (P.y₀ a) + w a) fun l => ev l (P.φ l)) G : S) : Ω) =
        eval₂ π (Sum.elim y (P.seriesValue π y)) G := fun G => by
    refine (eval₂_comp_left S.subtype ι _ G).trans ?_
    congr 1; funext v; rcases v with a | l
    · simp [w]
    · rfl
  have hXK : ∀ K : Ideal S, M ≤ K → (∀ a, w a ∈ K) → ∀ l i, ev l (MvPowerSeries.X i) ∈ K := fun K h1 h2 l i => by
    rw [hX]; exact add_mem (h1 (hM _ (P.harg l i))) (h2 _)
  have hK := hXK (M ⊔ W) le_sup_left fun a => Ideal.mem_sup_right (hwW a)
  have hstep := HenselRepresentatives.mem_sup_sq_of_sub_initialValue_mem ι M (M ⊔ W) le_sup_left hM P w (fun l => ev l (P.φ l))
    (fun a => Ideal.mem_sup_right (hwW a)) (fun l => by rw [← hC]; exact HenselRepresentatives.map_sub_map_C_constantCoeff_mem _ _ (hK l) _)
    (fun l => by have := HenselRepresentatives.map_sub_linear_mem_sq _ _ (hK l) (P.φ l); simp only [hC, hX] at this; exact this)
    (fun j => Subtype.ext (by rw [hval]; exact hy.1 j))
  have hWm : W ≤ maximalIdeal S := by
    rw [maximalIdeal_eq_normLtOneIdeal hS, Ideal.span_le]; rintro _ ⟨a, rfl⟩; exact (mem_normLtOneIdeal_iff hS.le _).2 (hy.2 a)
  have hle : W ≤ M ⊔ (maximalIdeal S) • W := by
    rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
    refine (show M ⊔ (M ⊔ W) ^ 2 ≤ M ⊔ (maximalIdeal S) • W from sup_le le_sup_left ?_) (hstep a)
    rw [pow_two, Ideal.mul_sup, Ideal.sup_mul M W W]
    have e1 : (M ⊔ W) * M ≤ M := Ideal.mul_le.2 fun a _ b hb => M.mul_mem_left a hb
    have e2 : M * W ≤ M := Ideal.mul_le.2 fun a ha b _ => M.mul_mem_right b ha
    have e3 : W * W ≤ maximalIdeal S * W := Ideal.mul_mono_left hWm
    exact sup_le (e1.trans le_sup_left) (sup_le (e2.trans le_sup_left) (e3.trans le_sup_right))
  have hWM : W ≤ M := Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range w))
    (maximalIdeal_le_jacobson _) hle
  have hcong : Ideal.Quotient.mk M (eval₂ ι (Sum.elim (fun a => ι (P.y₀ a) + w a) fun l => ev l (P.φ l)) z) =
      Ideal.Quotient.mk M (ι (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z)) := by
    rw [aeval_def, eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
    congr 1; funext v; rcases v with a | l
    · exact Ideal.Quotient.eq.2 (by simpa using hWM (hwW a))
    · exact Ideal.Quotient.eq.2 (by
        simp only [Sum.elim_inr, Function.comp]; rw [← hC]
        exact HenselRepresentatives.map_sub_map_C_constantCoeff_mem _ _ (hXK M le_rfl (fun a => hWM (hwW a)) l) _)
  have hfin := add_mem (Ideal.Quotient.eq.1 hcong) (hM _ hz)
  rw [map_sub, sub_add_sub_cancel] at hfin
  have : ((_ : S) : Ω) / μ ∈ S := hfin
  rwa [AddSubgroupClass.coe_sub, hval, ← hfz π hA y hy] at this

end Desingularization.LogResolution.ThickLocalUniformization.henselValues
