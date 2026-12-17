import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FormalParametrization
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BinomialCongruence
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SpecializationMaps
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

namespace ElementaryMatrixFiltration

lemma support_of_add (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] (f : PowerSeries κ)
    (h : mapAtPrime κ f = mapAtZero κ f + mapAtOne κ f) : ∀ n, PowerSeries.coeff n f ≠ 0 → ∃ e, n = p ^ e := by
  intro n hn
  by_contra hne
  push_neg at hne
  obtain ⟨h0, h1⟩ := map_add_coeff f h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact hn h0
  · obtain ⟨i, hi0, hin, hndvd⟩ := exists_choose_not_dvd p n hpos (fun e he => hne e he)
    have := h1 n i hi0 hin
    have hc : (n.choose i : κ) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff κ p]
    exact hn ((mul_eq_zero.mp this).resolve_left hc)

lemma aeval_one_of_const {κ : Type u} [Field κ] {M m : ℕ}
    (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin M × Fin M) κ))
    (hs0 : (σ.map (aeval fun z => (1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) z.1 z.2)).map
      (PowerSeries.coeff 0) = 1) :
    σ.map (aeval fun z => (1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) z.1 z.2) = 1 := by
  classical
  have e1 : (fun z : Fin M × Fin M => (1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) z.1 z.2) =
      ⇑(algebraMap κ (PowerSeries κ)) ∘ (fun z => (1 : Matrix (Fin M) (Fin M) κ) z.1 z.2) := by
    funext z; by_cases h : z.1 = z.2 <;> simp [Matrix.one_apply, h]
  rw [e1] at hs0 ⊢
  ext a l
  have := congrFun (congrFun hs0 a) l
  simp only [Matrix.map_apply, aeval_algebraMap_apply] at this ⊢
  rw [show (PowerSeries.coeff 0) ((algebraMap κ (PowerSeries κ)) _) = _ from PowerSeries.coeff_zero_C _] at this
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end ElementaryMatrixFiltration

theorem exists_matrix_normal_form (p : ℕ) [Fact p.Prime] (hU : unwindingFun.{u} p) : unwoundFrameMatrix.{u} p := by
  intro κ _ _ M ψ hψUT hψ0 hit
  classical
  by_cases hψ1 : ψ = 1
  · refine ⟨0, fun N _ m σ J _ _ hs0 hsne _ => ?_⟩
    subst hψ1
    exact absurd (aeval_one_of_const σ hs0) hsne
  have hM : M ≠ 0 := by
    rintro rfl; exact hψ1 (Matrix.ext fun a => a.elim0)
  have : NeZero M := ⟨hM⟩
  let ψc : ℕ → Matrix (Fin M) (Fin M) κ := fun n => ψ.map (PowerSeries.coeff n)
  have hitc : ∀ i j : ℕ, ψc i * ψc j = ((i + j).choose i : κ) • ψc (i + j) := hit
  let S : Set (Matrix (Fin M) (Fin M) κ) := Set.range fun n : ℕ => ψc (n + 1)
  have hlev : ∀ n, 1 ≤ n → InLevel 1 (ψc n) := by
    intro n hn a l hal
    simp only [ψc, Matrix.map_apply]
    rcases Nat.lt_or_ge (a : ℕ) l with h | h
    · rw [hψUT.2 a l h, map_zero]
    · have : a = l := Fin.ext (by omega)
      subst this; rw [hψUT.1 a, PowerSeries.coeff_one, if_neg (by omega)]
  have hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact iterate_comm ψc hitc _ _
  have hS : ∀ x ∈ S, InLevel 1 x ∧ x ^ p = 0 := by
    rintro _ ⟨i, rfl⟩; exact ⟨hlev _ (by omega), iterate_pow_eq_zero p ψc hitc _ (by omega)⟩
  obtain ⟨N, Pent, hP⟩ := formal_parametrization S hSc hS
  let W : Submodule κ (Matrix (Fin M) (Fin M) κ) := Subalgebra.toSubmodule (Algebra.adjoin κ S) ⊓ levelCount 1
  let bas := Module.finBasis κ W
  have hmemW : ∀ n, n ≠ 0 → ψc n ∈ W := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨Algebra.subset_adjoin ⟨k, rfl⟩, hlev _ (by omega)⟩
  let β : Fin (Module.finrank κ W) → PowerSeries κ := fun j => PowerSeries.mk fun n =>
    if h : n = 0 then 0 else bas.repr ⟨ψc n, hmemW n h⟩ j
  have hψdec : ψ = 1 + ∑ j, β j • (bas j : Matrix (Fin M) (Fin M) κ).map (algebraMap κ (PowerSeries κ)) := by
    ext a l n
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_add, map_sum,
      smul_eq_mul]
    simp_rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_mul_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := congrFun (congrFun hψ0 a) l
      simp only [Matrix.map_apply] at this
      rw [this]
      simp only [β, PowerSeries.coeff_mk]
      by_cases h : a = l <;> simp [Matrix.one_apply, h]
    · have hn0 : n ≠ 0 := by omega
      have e1 : PowerSeries.coeff n ((1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) a l) = 0 := by
        by_cases h : a = l <;> simp [Matrix.one_apply, h, PowerSeries.coeff_one, hn0]
      rw [e1, zero_add]
      simp only [β, PowerSeries.coeff_mk, dif_neg hn0]
      have h := congrArg (fun x : W => (x : Matrix (Fin M) (Fin M) κ) a l) (bas.sum_repr ⟨ψc n, hmemW n hn0⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h]; rfl
  obtain ⟨hom1, inj1, surj1⟩ := hP (PowerSeries κ)
  obtain ⟨t, ht⟩ := surj1 _ β (fun j => (bas j : Matrix (Fin M) (Fin M) κ))
    (fun j => ⟨(bas j).2.1, (bas j).2.2⟩)
  rw [← hψdec] at ht
  obtain ⟨hom2, inj2, -⟩ := hP (MvPowerSeries (Fin 2) κ)
  have hmapρ : ∀ ρ : PowerSeries κ →ₐ[κ] MvPowerSeries (Fin 2) κ,
      Pent.map (aeval fun i => ρ (t i)) = ψ.map ρ := by
    intro ρ; rw [← ht]
    refine Matrix.ext fun a l => ?_
    simp only [Matrix.map_apply]
    exact (DFunLike.congr_fun (comp_aeval t ρ) (Pent a l)).symm
  have hadd : (fun i => mapAtPrime κ (t i)) = (fun i => mapAtZero κ (t i)) + (fun i => mapAtOne κ (t i)) := by
    apply inj2
    rw [hom2, hmapρ, hmapρ, hmapρ, map_iterate ψ hit]
  have hsupp : ∀ i n, PowerSeries.coeff n (t i) ≠ 0 → ∃ e, n = p ^ e := fun i =>
    support_of_add p (t i) (congrFun hadd i)
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hψ1
    have h00 := hom1 0 0
    rw [add_zero, ht] at h00
    exact isIdempotentElem ψ hψUT h00
  obtain ⟨M₀, hM₀⟩ := hU κ N t hsupp ht0
  refine ⟨M₀, fun Nn hNn m σ J _ hStab hs0 hsne hdiv => ?_⟩
  obtain ⟨m', χ, -, -, hfac⟩ := hM₀ Nn hNn
  let fP : Fin m → Fin m → MvPolynomial (Fin N) κ := fun a l =>
    bind₁ (fun z : Fin M × Fin M => Pent z.1 z.2) (σ a l)
  have hfP : ∀ a l, aeval t (fP a l) = aeval (fun z : Fin M × Fin M => ψ z.1 z.2) (σ a l) := by
    intro a l
    have e : (fun i : Fin M × Fin M => aeval t (Pent i.1 i.2)) = fun z => ψ z.1 z.2 :=
      funext fun z => by rw [← ht]; rfl
    simp only [fP]; rw [aeval_bind₁, e]
  choose f' hf' using fun a l => (hfac (fP a l) (by
    intro n hn; rw [hfP] at hn; exact hdiv a l n hn)).exists
  let Ψ : MvPolynomial (Fin m') κ →ₐ[κ] PowerSeries κ := aeval fun l => applyMap p (χ l) t
  have hΨinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    have hdiv0 : ∀ n, PowerSeries.coeff n (aeval t (0 : MvPolynomial (Fin N) κ)) ≠ 0 → p ^ Nn ∣ n := by
      intro n hn; simp at hn
    exact (hfac 0 hdiv0).unique (by rw [map_zero]; exact hQ.symm) (by rw [map_zero, map_zero])
  let f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m') κ) := Matrix.of f'
  have hsf : σ.map (aeval fun z : Fin M × Fin M => ψ z.1 z.2) = f.map Ψ := by
    ext a l
    simp only [Matrix.map_apply, f, Matrix.of_apply]
    rw [← hfP, hf' a l]
  have hst : Stabilizer C J f := by
    refine stabilizer_eq_of_injective J Ψ hΨinj f ?_
    rw [← hsf]; exact hStab
  have hconst : ∀ i, PowerSeries.constantCoeff (t i) = 0 := fun i => by
    by_contra h
    obtain ⟨e, he⟩ := hsupp i 0 (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    exact absurd he (pow_pos (Fact.out : p.Prime).pos e).ne
  have hcc : (PowerSeries.constantCoeff).comp (Ψ : MvPolynomial (Fin m') κ →+* PowerSeries κ) = eval 0 := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun l => ?_)
    · simp [Ψ]
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, Ψ, aeval_X, eval_X, Pi.zero_apply]
      unfold applyMap
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.sum_def, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [map_mul, map_pow, hconst i, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero), mul_zero]
  have h0 : f.map (eval 0) = 1 := by
    rw [hsf] at hs0
    ext a l
    have := congrFun (congrFun hs0 a) l
    simp only [Matrix.map_apply] at this ⊢
    have hc := DFunLike.congr_fun hcc (f a l)
    rw [RingHom.comp_apply] at hc
    rw [← hc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact this
  have hne : f ≠ 1 := by
    intro h; apply hsne
    rw [hsf, h]
    ext a l
    by_cases ha : a = l <;> simp [Matrix.one_apply, ha]
  exact not_isWound_of_exists_subgroup J f hst h0 hne

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
