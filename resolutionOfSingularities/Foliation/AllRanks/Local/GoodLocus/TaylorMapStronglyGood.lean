import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CohenChartAndIzumiInputs
import Foliation.AllRanks.Local.TerminalCase.TaylorMapTransfersFoliation

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPowerSeries Statement.RationalCharts GoodLocus TerminalCase

section Tay

variable {k O : Type*} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] {n : ℕ}

noncomputable def taylorExtendDerivation (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (D : Derivation k O O) :
    Derivation k (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k) :=
  ∑ i, ι (D (x i)) • MvPowerSeries.pderiv (R := k) i

theorem taylorExtendDerivation_X (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (D : Derivation k O O) (i : Fin n) :
    taylorExtendDerivation ι x D (X i) = ι (D (x i)) :=
  CodimOne.PowerSeries.sum_smul_pderiv_X _ i

theorem mem_maximalIdeal_of_chartMap_mem (ι : O →ₐ[k] MvPowerSeries (Fin n) k) {z : O}
    (hz : ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k)) : z ∈ maximalIdeal O := by
  by_contra h
  have hu : IsUnit z := by
    by_contra hu; exact h ((IsLocalRing.mem_maximalIdeal z).2 hu)
  exact (IsLocalRing.mem_maximalIdeal _).1 hz (hu.map ι)

theorem sub_algebraMap_constantCoeff_mem_maximalIdeal (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (z : O) :
    z - algebraMap k O (constantCoeff (ι z)) ∈ maximalIdeal O := by
  refine mem_maximalIdeal_of_chartMap_mem ι ?_
  rw [mem_maximalIdeal_iff_constantCoeff_eq_zero, map_sub, AlgHom.commutes, map_sub]
  simp [MvPowerSeries.algebraMap_apply]

theorem eq_zero_of_mem_all_maximalIdeal_pow (f : MvPowerSeries (Fin n) k)
    (hf : ∀ N : ℕ, f ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N) : f = 0 := by
  have : IsRegularLocalRing (MvPowerSeries (Fin n) k) := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal k (Fin n)).1
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (MvPowerSeries (Fin n) k))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have : f ∈ ⨅ i : ℕ, maximalIdeal (MvPowerSeries (Fin n) k) ^ i := Ideal.mem_iInf.2 hf
  rw [h] at this
  exact (Submodule.mem_bot _).1 this

theorem taylorExtendDerivation_chartMap (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (hx : ∀ i, ι (x i) = X i)
    (hspan : Ideal.span (Set.range x) = maximalIdeal O) (D : Derivation k O O) (z : O) :
    taylorExtendDerivation ι x D (ι z) = ι (D z) := by
  classical
  let g : O →+ MvPowerSeries (Fin n) k :=
    ((taylorExtendDerivation ι x D).toLinearMap.toAddMonoidHom.comp ι.toRingHom.toAddMonoidHom) -
      (ι.toRingHom.toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
  have hg : ∀ z, g z = taylorExtendDerivation ι x D (ι z) - ι (D z) := fun z => rfl
  have hmul : ∀ a b, g (a * b) = ι a * g b + ι b * g a := fun a b => by
    simp only [hg, map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hk : ∀ c : k, g (algebraMap k O c) = 0 := fun c => by
    simp only [hg, AlgHom.commutes, Derivation.map_algebraMap, map_zero, sub_self]
  have hxi : ∀ i, g (x i) = 0 := fun i => by
    simp only [hg, hx, taylorExtendDerivation_X, sub_self]
  have hall : ∀ N : ℕ, ∀ z, g z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N := by
    intro N
    induction N with
    | zero => intro z; simp
    | succ N ih =>
      intro z
      have hw := sub_algebraMap_constantCoeff_mem_maximalIdeal ι z
      rw [← hspan] at hw
      obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hw
      have e : z = algebraMap k O (constantCoeff (ι z)) + ∑ i, r i * x i := by
        rw [hr]; ring
      rw [e, map_add, hk, zero_add, map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [hmul, hxi, MulZeroClass.mul_zero, zero_add, hx, pow_succ']
      exact Ideal.mul_mem_mul ((mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _)) (ih _)
  exact sub_eq_zero.1 (eq_zero_of_mem_all_maximalIdeal_pow _ (fun N => hall N z))

theorem derivation_ext_of_chartMap (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (hx : ∀ i, ι (x i) = X i)
    (D E : Derivation k (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k))
    (h : ∀ z, D (ι z) = E (ι z)) : D = E := by
  have h0 := CodimOne.PowerSeries.derivation_eq_zero_of_X (D - E) (fun i => by
    rw [Derivation.sub_apply, ← hx, h, sub_self])
  exact sub_eq_zero.1 h0

theorem restrictScalarsDerivation_lie_mvPowerSeries (D E : Derivation k (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k)) :
    restrictScalarsDerivation k ⁅D, E⁆ = ⁅restrictScalarsDerivation k D, restrictScalarsDerivation k E⁆ :=
  Derivation.ext fun f => by simp only [restrictScalarsDerivation_apply, Derivation.commutator_apply]

set_option maxHeartbeats 2000000 in

theorem isStronglyGood_span_taylorExtendDerivation [CharZero k] [IsDomain O] [IsRegularLocalRing O] (ι : O →ₐ[k] MvPowerSeries (Fin n) k)
    (x : Fin n → O) (hinj : Function.Injective ι) (hx : ∀ i, ι (x i) = X i)
    (hspan : Ideal.span (Set.range x) = maximalIdeal O) {ρ : ℕ} (δ : Fin ρ → Derivation k O O)
    (hli : LinearIndependent O δ) (hbr : ∀ i j, ∃ c : Fin ρ → O, ⁅δ i, δ j⁆ = ∑ l, c l • δ l)
    (hSG : IsStronglyGood (Submodule.span O (Set.range δ))) :
    CodimOne.ClosedForms.IsFreeInvolutiveLogModule k (∅ : Finset (Fin n))
        (Submodule.span (MvPowerSeries (Fin n) k) (Set.range fun j => taylorExtendDerivation ι x (δ j))) ρ ∧
      CodimOne.ClosedForms.IsBasisOfDerivationSubmodule k (Submodule.span (MvPowerSeries (Fin n) k) (Set.range fun j => taylorExtendDerivation ι x (δ j)))
        (fun j => taylorExtendDerivation ι x (δ j)) ∧
      IsStronglyGood (Submodule.span (MvPowerSeries (Fin n) k) (Set.range fun j => taylorExtendDerivation ι x (δ j))) := by
  classical
  set O' := MvPowerSeries (Fin n) k with hO'
  have hcomp : ∀ (D : Derivation k O O) (z : O), taylorExtendDerivation ι x D (ι z) = ι (D z) :=
    fun D z => taylorExtendDerivation_chartMap ι x hx hspan D z
  set δh : Fin ρ → Derivation k O' O' := fun j => taylorExtendDerivation ι x (δ j) with hδhdef
  have hδh : ∀ j z, δh j (ι z) = ι (δ j z) := fun j z => hcomp (δ j) z
  have hadd : ∀ D E : Derivation k O O, taylorExtendDerivation ι x (D + E) = taylorExtendDerivation ι x D + taylorExtendDerivation ι x E := fun D E =>
    derivation_ext_of_chartMap ι x hx _ _ fun z => by rw [hcomp, Derivation.add_apply, Derivation.add_apply, hcomp, hcomp, map_add]
  have hsmul : ∀ (a : O) (D : Derivation k O O), taylorExtendDerivation ι x (a • D) = ι a • taylorExtendDerivation ι x D := fun a D =>
    derivation_ext_of_chartMap ι x hx _ _ fun z => by
      rw [hcomp, Derivation.smul_apply, Derivation.smul_apply, hcomp, smul_eq_mul, smul_eq_mul, map_mul]
  have hlie : ∀ D E : Derivation k O O, taylorExtendDerivation ι x ⁅D, E⁆ = ⁅taylorExtendDerivation ι x D, taylorExtendDerivation ι x E⁆ := fun D E =>
    derivation_ext_of_chartMap ι x hx _ _ fun z => by
      rw [hcomp, Derivation.commutator_apply, Derivation.commutator_apply, hcomp, hcomp, hcomp, hcomp, map_sub]
  haveI : IsRegularLocalRing O' := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal k (Fin n)).1
  letI : Algebra O O' := ι.toRingHom.toAlgebra
  have halg : ∀ a : O, algebraMap O O' a = ι a := fun a => rfl
  have hPm : ∀ a ∈ maximalIdeal O, ι a ∈ maximalIdeal O' := by
    intro a ha
    rw [← hspan] at ha
    refine Submodule.span_induction (fun y hy => ?_) (by rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a b _ hb => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) ha
    obtain ⟨v, rfl⟩ := hy
    rw [hx]; exact (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _)
  haveI : IsLocalHom (algebraMap O O') := ⟨fun a ha => by
    by_contra hna
    exact (IsLocalRing.mem_maximalIdeal _).1 (hPm a ((IsLocalRing.mem_maximalIdeal _).2 hna)) ha⟩
  let ext : Derivation k O O → Derivation k O' O' := fun D => taylorExtendDerivation ι x D
  set TT := Submodule.span O (Set.range δ) with hTT
  have hext : IsDerivationExtension TT ext := by
    refine ⟨fun D _ E _ => ?_, fun a D _ => ?_, fun D _ f => ?_, fun D _ E _ => ?_⟩
    · simp only [ext, hadd]
    · simp only [ext, hsmul, halg]
    · simp only [ext, halg, hcomp]
    · simp only [ext, hlie]
  have hCH : ExtensionMapsIntoMaximalIdeal TT ext := by
    intro D _ hD g
    simp only [ext, taylorExtendDerivation, CodimOne.PowerSeries.derivation_sum_apply]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul]
    refine Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem _ (hD _)
  have hreg0 : ∀ a : O, a ≠ 0 → IsSMulRegular O' (algebraMap O O' a) := by
    intro a ha y z hyz
    have hne : ι a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
    exact mul_left_cancel₀ hne hyz
  have hcot : CotangentInjective O O' := by
    refine cotangentInjective_of_generators x (fun j => ?_) hspan fun A hA => ?_
    · rw [← hspan]; exact Ideal.subset_span ⟨j, rfl⟩
    · simp only [halg, hx] at hA
      exact mem_maximalIdeal_of_linear_sum_mem_sq id (fun a b h => h) A hA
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
    have e : ⁅δh i, δh j⁆ = ∑ l, ι (c l) • δh l := by
      refine derivation_ext_of_chartMap ι x hx _ _ fun z => ?_
      rw [Derivation.commutator_apply, hδh, hδh, hδh, hδh, ← map_sub, ← Derivation.commutator_apply, hc,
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
    have hmemL : δh j ∈ CodimOne.PowerSeries.logDerivations k (MvPowerSeries (Fin n) k)
        (fun i : ↥(∅ : Finset (Fin n)) => X i.1) := by
      rw [CodimOne.PowerSeries.mem_logDerivations_iff]
      rintro ⟨s, hs⟩
      exact absurd hs (Finset.notMem_empty s)
    exact hmemL
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hbrh i j

end Tay

end Foliation.AllRanks.Local.GoodLocus
