import Mathlib
import Foliation.AllRanks.Local.GoodLocus.FormalModelAlongArcBasics

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries IsLocalRing Statement.RationalCharts GoodLocus TerminalCase

section Model

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {O : Type u} [CommRing O] [IsLocalRing O] [Algebra k O]

set_option maxHeartbeats 2000000 in

theorem pushDerivation_isBasis_freeInvolutive [IsDomain O] [IsRegularLocalRing O] (J : O →ₐ[k] MvPowerSeries (Option (Fin n)) k)
    (x : Fin n → O) (φ : Fin n → PowerSeries k)
    (hJx : ∀ i, J (x i) = X (some i) + embedTVariable k n (φ i)) (hφ : ∀ i, PowerSeries.constantCoeff (φ i) = 0)
    (hspan : Ideal.span (Set.range x) = maximalIdeal O)
    (hres : ∀ z : O, ∃ c : k, z - algebraMap k O c ∈ maximalIdeal O)
    (hinj : Function.Injective J) {ρ : ℕ} (δ : Fin ρ → Derivation k O O)
    (hli : LinearIndependent O δ) (hbr : ∀ i j, ∃ c : Fin ρ → O, ⁅δ i, δ j⁆ = ∑ l, c l • δ l)
    (hSG : IsStronglyGood (Submodule.span O (Set.range δ))) :
    CodimOne.ClosedForms.IsFreeInvolutiveLogModule k (∅ : Finset (Option (Fin n)))
        (Submodule.span (MvPowerSeries (Option (Fin n)) k) (Set.range fun j => pushDerivation J x (δ j))) ρ ∧
      CodimOne.ClosedForms.IsBasisOfDerivationSubmodule k (Submodule.span (MvPowerSeries (Option (Fin n)) k) (Set.range fun j => pushDerivation J x (δ j)))
        (fun j => pushDerivation J x (δ j)) ∧
      IsStronglyGood (Submodule.span (MvPowerSeries (Option (Fin n)) k) (Set.range fun j => pushDerivation J x (δ j))) := by
  classical
  set O' := MvPowerSeries (Option (Fin n)) k with hO'
  have hcomp : ∀ (D : Derivation k O O) (z : O), pushDerivation J x D (J z) = J (D z) :=
    fun D z => pushDerivation_map J x φ hJx hφ hspan hres D z
  have hnone : ∀ D : Derivation k O O, pushDerivation J x D (X none) = 0 := pushDerivation_X_none J x
  have hext' : ∀ (D E : Derivation k O' O'), D (X none) = 0 → E (X none) = 0 → (∀ z, D (J z) = E (J z)) →
      D = E :=
    fun D E hD hE h => derivation_ext_of_kills_t φ D E hD hE fun i => by rw [← hJx, h]
  set δh : Fin ρ → Derivation k O' O' := fun j => pushDerivation J x (δ j) with hδhdef
  have hδh : ∀ j z, δh j (J z) = J (δ j z) := fun j z => hcomp (δ j) z
  have hnh : ∀ j, δh j (X none) = 0 := fun j => hnone (δ j)
  have hadd : ∀ D E : Derivation k O O, pushDerivation J x (D + E) = pushDerivation J x D + pushDerivation J x E := fun D E =>
    hext' _ _ (hnone _) (by rw [Derivation.add_apply, hnone, hnone, add_zero]) fun z => by
      rw [hcomp, Derivation.add_apply, Derivation.add_apply, hcomp, hcomp, map_add]
  have hsmul : ∀ (a : O) (D : Derivation k O O), pushDerivation J x (a • D) = J a • pushDerivation J x D := fun a D =>
    hext' _ _ (hnone _) (by rw [Derivation.smul_apply, hnone, smul_zero]) fun z => by
      rw [hcomp, Derivation.smul_apply, Derivation.smul_apply, hcomp, smul_eq_mul, smul_eq_mul, map_mul]
  have hlie : ∀ D E : Derivation k O O, pushDerivation J x ⁅D, E⁆ = ⁅pushDerivation J x D, pushDerivation J x E⁆ := fun D E =>
    hext' _ _ (hnone _) (by rw [Derivation.commutator_apply, hnone, hnone, map_zero, map_zero, sub_self])
      fun z => by
        rw [hcomp, Derivation.commutator_apply, Derivation.commutator_apply, hcomp, hcomp, hcomp, hcomp, map_sub]
  haveI : IsRegularLocalRing O' := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal k (Option (Fin n))).1
  letI : Algebra O O' := J.toRingHom.toAlgebra
  have halg : ∀ a : O, algebraMap O O' a = J a := fun a => rfl
  have hPm : ∀ a ∈ maximalIdeal O, J a ∈ maximalIdeal O' := map_mem_maximalIdeal J x φ hJx hφ hspan
  haveI : IsLocalHom (algebraMap O O') := ⟨fun a ha => by
    by_contra hna
    exact (IsLocalRing.mem_maximalIdeal _).1 (hPm a ((IsLocalRing.mem_maximalIdeal _).2 hna)) ha⟩
  let ext : Derivation k O O → Derivation k O' O' := fun D => pushDerivation J x D
  set TT := Submodule.span O (Set.range δ) with hTT
  have hext : IsDerivationExtension TT ext := by
    refine ⟨fun D _ E _ => ?_, fun a D _ => ?_, fun D _ f => ?_, fun D _ E _ => ?_⟩
    · simp only [ext, hadd]
    · simp only [ext, hsmul, halg]
    · simp only [ext, halg, hcomp]
    · simp only [ext, hlie]
  have hCH : ExtensionMapsIntoMaximalIdeal TT ext := by
    intro D _ hD g
    simp only [ext, pushDerivation, CodimOne.PowerSeries.derivation_sum_apply]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul]
    refine Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem _ (hD _)
  have hreg0 : ∀ a : O, a ≠ 0 → IsSMulRegular O' (algebraMap O O' a) := by
    intro a ha y z hyz
    have hne : J a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
    exact mul_left_cancel₀ hne hyz
  have hcot : CotangentInjective O O' := by
    refine cotangentInjective_of_generators x (fun j => ?_) hspan fun A hA => ?_
    · rw [← hspan]; exact Ideal.subset_span ⟨j, rfl⟩
    · choose q hq using fun i => exists_embedTVariable_eq_X_mul_of_constantCoeff_eq_zero (n := n) (hφ i)
      let A' : Option (Fin n) → O' := fun v => Option.elim v (∑ j, A j * embedTVariable k n (q j)) A
      have e : ∑ v, A' v * X (id v) = ∑ j, A j * algebraMap O O' (x j) := by
        rw [Fintype.sum_option]
        simp only [A', Option.elim, id, halg, hJx, hq, _root_.mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      intro j
      have := mem_maximalIdeal_of_linear_sum_mem_sq id (fun a b h => h) A' (e ▸ hA) (some j)
      simpa [A'] using this
  let Z := Module.Basis.span hli
  have hZ : ∀ i, (Z i : Derivation k O O) = δ i := fun i => by
    simp only [Z, Module.Basis.span_apply]
  haveI : Module.Free O TT := Module.Free.of_basis Z
  haveI : Module.Finite O TT := Module.Finite.of_basis Z
  have hinv : ∀ D ∈ TT, ∀ E ∈ TT, ⁅D, E⁆ ∈ TT := by
    refine span_lie_closed_of_lie_mem_span _ fun D hD E hE => ?_
    obtain ⟨i, rfl⟩ := hD
    obtain ⟨j, rfl⟩ := hE
    obtain ⟨c, hc⟩ := hbr i j
    rw [hc]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hSG' := (extendedDerivations_free_involutive_isStronglyGood hreg0 hcot TT hinv hext hCH).2 hSG
  have hspanEq : extendedDerivations TT ext = (Submodule.span O' (Set.range δh)).map (restrictScalarsDerivation k) := by
    rw [← extendedDerivations_eq_span hext Z, Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span O' ∘ Set.range)
    funext i
    simp only [Function.comp_apply, hZ, ext]
    rfl
  rw [hspanEq] at hSG'
  have hSGh : IsStronglyGood (Submodule.span O' (Set.range δh)) := isStronglyGood_of_map_restrictScalarsDerivation k _ hSG'
  have hliZ := linearIndependent_ext_basis hreg0 TT Z hext
  have hlih : LinearIndependent O' δh := by
    have e : (fun i => ext (Z i : Derivation k O O)) = (restrictScalarsDerivation k) ∘ δh := by
      funext i; simp only [hZ, ext]; rfl
    rw [e] at hliZ
    exact LinearIndependent.of_comp _ hliZ
  have hbrh : ∀ i j, ⁅δh i, δh j⁆ ∈ Submodule.span O' (Set.range δh) := by
    intro i j
    obtain ⟨c, hc⟩ := hbr i j
    have e : ⁅δh i, δh j⁆ = ∑ l, J (c l) • δh l := by
      refine hext' _ _ ?_ ?_ fun z => ?_
      · rw [Derivation.commutator_apply, hnh, hnh, map_zero, map_zero, sub_self]
      · rw [CodimOne.PowerSeries.derivation_sum_apply]
        exact Finset.sum_eq_zero fun l _ => by rw [Derivation.smul_apply, hnh, smul_zero]
      · rw [Derivation.commutator_apply, hδh, hδh, hδh, hδh, ← map_sub, ← Derivation.commutator_apply, hc,
          CodimOne.PowerSeries.derivation_sum_apply, CodimOne.PowerSeries.derivation_sum_apply, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hδh]
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hbasis : CodimOne.ClosedForms.IsBasisOfDerivationSubmodule k (Submodule.span O' (Set.range δh)) δh := by
    refine ⟨fun j => Submodule.subset_span ⟨j, rfl⟩, fun D hD => ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O').1 hD
    refine ⟨c, hc.symm, fun c' hc' => ?_⟩
    have h0 : ∑ j, (c' j - c j) • δh j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hc', hc, sub_self]
    funext j
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hlih _ h0 j)
  refine ⟨⟨?_, ⟨δh, hbasis⟩, span_lie_closed_of_lie_mem_span _ ?_⟩, hbasis, hSGh⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmemL : δh j ∈ CodimOne.PowerSeries.logDerivations k (MvPowerSeries (Option (Fin n)) k)
        (fun i : ↥(∅ : Finset (Option (Fin n))) => X i.1) := by
      rw [CodimOne.PowerSeries.mem_logDerivations_iff]
      rintro ⟨s, hs⟩
      exact absurd hs (Finset.notMem_empty s)
    exact hmemL
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hbrh i j

end Model

end Foliation.AllRanks.Local.GoodLocus
