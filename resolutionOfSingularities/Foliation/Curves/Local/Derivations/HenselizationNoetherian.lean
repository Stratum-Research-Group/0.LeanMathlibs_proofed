import Foliation.Curves.Local.Derivations.HenselRootLocalization

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {κ : IntermediateField k Ω} {n : ℕ} {z : Fin n → Ω}

variable (κ z) in

noncomputable def adjoinVarsRoot (η : Ω) : Subalgebra k Ω :=
  ((MvPolynomial.aeval (fun o : Option (Fin n) => o.elim η z) :
    MvPolynomial (Option (Fin n)) κ →ₐ[κ] Ω).restrictScalars k).range

theorem isNoetherianRing_adjoinVarsRoot (η : Ω) : IsNoetherianRing (adjoinVarsRoot κ z η) :=
  isNoetherianRing_of_surjective (MvPolynomial (Option (Fin n)) κ) (adjoinVarsRoot κ z η)
    (AlgHom.rangeRestrict _).toRingHom (AlgHom.rangeRestrict_surjective _)

theorem adjoinVars_le_adjoinVarsRoot (η : Ω) : adjoinVars κ z ≤ adjoinVarsRoot κ z η := by
  rintro _ ⟨Q, rfl⟩
  refine ⟨MvPolynomial.rename some Q, ?_⟩
  change MvPolynomial.aeval _ (MvPolynomial.rename some Q) = MvPolynomial.aeval z Q
  rw [MvPolynomial.aeval_rename]; rfl

theorem root_mem_adjoinVarsRoot (η : Ω) : η ∈ adjoinVarsRoot κ z η :=
  ⟨MvPolynomial.X none, by simp⟩

theorem adjoinVarsRoot_le_adjoinLocalization (η : Ω) : adjoinVarsRoot κ z η ≤ adjoinLocalization (adjoinVars κ z) η := by
  rintro _ ⟨Q, rfl⟩
  change MvPolynomial.aeval _ Q ∈ _
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact adjoinVars_le_adjoinLocalization η (subset_adjoinVars (Or.inl a.2))
  | add p q hp hq => rw [_root_.map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [_root_.map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp ?_
    cases i with
    | none => exact self_mem_adjoinLocalization _ η
    | some i => exact adjoinVars_le_adjoinLocalization η (subset_adjoinVars (Or.inr ⟨i, rfl⟩))

section Norm
variable (hκ : ∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1) (hz : ∀ i, ‖z i‖ < 1)
include hκ hz

theorem isNoetherianRing_adjoinLocalization {η : Ω} (hη : ‖η‖ < 1) : IsNoetherianRing (adjoinLocalization (adjoinVars κ z) η) := by
  have hdl := isDominatedLocalSubring_adjoinLocalization hκ hz hη
  let A := adjoinLocalization (adjoinVars κ z) η
  let T := adjoinVarsRoot κ z η
  letI : Algebra T A := (Subalgebra.inclusion (adjoinVarsRoot_le_adjoinLocalization η)).toRingHom.toAlgebra
  let M : Submonoid T :=
    { carrier := {t | ‖(t : Ω)‖ = 1}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, norm_mul] at ha hb ⊢
        rw [ha, hb, mul_one]
      one_mem' := by simp }
  have hTA : ∀ t : T, ((algebraMap T A t : A) : Ω) = t := fun _ => rfl
  have hloc : IsLocalization M A := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun a => ?_, fun {x y} hxy => ?_⟩
    · rw [isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hdl, hTA]; exact y.1.2 |> fun _ => y.2
    · obtain ⟨x, P, Q, hQ, rfl⟩ := a
      have hPT : aeval η P ∈ T := aeval_mem_subalgebra_of_le T (fun s hs => adjoinVars_le_adjoinVarsRoot η hs) (root_mem_adjoinVarsRoot η) P
      have hQT : aeval η Q ∈ T := aeval_mem_subalgebra_of_le T (fun s hs => adjoinVars_le_adjoinVarsRoot η hs) (root_mem_adjoinVarsRoot η) Q
      have hq0 : aeval η Q ≠ 0 := by intro h; rw [h, norm_zero] at hQ; exact zero_ne_one hQ
      refine ⟨(⟨aeval η P, hPT⟩, ⟨⟨aeval η Q, hQT⟩, hQ⟩), Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul, hTA]
      field_simp
    · refine ⟨1, ?_⟩
      have : (x : Ω) = y := by rw [← hTA x, ← hTA y, hxy]
      rw [Subtype.ext this]
  exact IsLocalization.isNoetherianRing M A (isNoetherianRing_adjoinVarsRoot η)

theorem adjoinLocalization_le_of_isDominatedHenselianSubring {η : Ω} (hη : IsHenselRoot (adjoinVars κ z) η) {H : Subalgebra k Ω}
    (hSH : adjoinVars κ z ≤ H) (hH : IsDominatedHenselianSubring H) : adjoinLocalization (adjoinVars κ z) η ≤ H := by
  obtain ⟨hηs, G, hG, hGr, hG1⟩ := hη
  have hS := norm_le_one_of_mem_adjoinVars hκ hz
  set F := G.map (algebraMap (adjoinVars κ z) Ω) with hF
  have hFc : ∀ i, ‖F.coeff i‖ ≤ 1 := fun i => by rw [hF, coeff_map]; exact hS _ (G.coeff i).2
  have hFr : F.IsRoot η := by rw [hF, IsRoot, eval_map_algebraMap]; exact hGr
  have hF1 : ‖F.coeff 1‖ = 1 := by rw [hF, coeff_map]; exact hG1
  obtain ⟨η', hη'H, hr', hs'⟩ := hH.2 F (hG.map _) (fun i => by rw [hF, coeff_map]; exact hSH (G.coeff i).2)
    (norm_coeff_zero_lt_one_of_root F hFc hηs hFr) hF1
  have e : η' = η := eq_of_isRoot_of_norm_lt_one F hFc hF1 hr' hFr hs' hηs
  rw [e] at hη'H
  rintro _ ⟨P, Q, hQ, rfl⟩
  have hA := aeval_mem_subalgebra_of_le H (fun s hs => hSH hs) hη'H
  rw [div_eq_mul_inv]
  exact mul_mem (hA P) (hH.1.2 _ (hA Q) hQ)

variable [CharZero k] (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
  (hSn : IsIntegrallyClosed (adjoinVars κ z))
include hac htriv1 hSn

theorem exists_henselRoot_adjoinLocalization_of_finset (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ henselizationIn k (adjoinVars κ z : Set Ω)) :
    ∃ η, IsHenselRoot (adjoinVars κ z) η ∧ ∀ x ∈ s, x ∈ adjoinLocalization (adjoinVars κ z) η := by
  classical
  have hS := norm_le_one_of_mem_adjoinVars hκ hz
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isHenselRoot_zero _, by simp⟩
  | insert x s _ ih =>
    obtain ⟨η2, h2, hs2⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨η1, h1, hx1⟩ := henselizationIn_le_normalFormSubalgebra hac htriv1 (adjoinVars κ z) hS hSn
      (hs x (Finset.mem_insert_self x s))
    obtain ⟨η, hη, l1, l2⟩ := exists_isHenselRoot_adjoinLocalization_sup hac htriv1 hS hSn h1 h2
    refine ⟨η, hη, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact l1 hx1
    · exact l2 (hs2 y hy)

end Norm

end Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal
