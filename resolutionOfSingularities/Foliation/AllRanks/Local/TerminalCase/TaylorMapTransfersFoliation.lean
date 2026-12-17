import Mathlib
import Foliation.AllRanks.Local.TerminalCase.TaylorMapOfHenselisation
import Foliation.AllRanks.Local.TerminalCase.FlatExtensionTransfer
import Foliation.CodimOne.ClosedForms.InvolutiveModuleStatements
import Foliation.CodimOne.PowerSeries.LogDerivationFrameBasis

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries IsLocalRing TerminalCase Statement.RationalCharts GoodLocus

set_option linter.style.haveILetI false

theorem cotangentInjective_of_generators {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O O'] [IsLocalRing O] [IsLocalRing O']
    [IsLocalHom (algebraMap O O')] {ι : Type*} [Fintype ι] (x : ι → O) (hxm : ∀ j, x j ∈ maximalIdeal O)
    (hx : Ideal.span (Set.range x) = maximalIdeal O)
    (hA : ∀ A : ι → O', ∑ j, A j * algebraMap O O' (x j) ∈ maximalIdeal O' ^ 2 → ∀ j, A j ∈ maximalIdeal O') :
    CotangentInjective O O' := by
  intro n f hfm hf c hc
  classical
  choose M hM using fun i => (Ideal.mem_span_range_iff_exists_fun).1 (hx.symm ▸ hfm i : f i ∈ Ideal.span (Set.range x))
  have hsum : ∑ i, c i * algebraMap O O' (f i) =
      ∑ j, (∑ i, c i * algebraMap O O' (M i j)) * algebraMap O O' (x j) := by
    simp only [← hM, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, _root_.mul_assoc]
    exact Finset.sum_comm
  rw [hsum] at hc
  have hAj := hA _ hc
  obtain ⟨p, C, Λ, hcC, hCind⟩ := exists_decomposition_linearIndependent_over_extension (κ := ResidueField O) (κ' := ResidueField O') (fun i => residue O' (c i))

  have hμ : ∀ j α, ∑ i, Λ α i * residue O (M i j) = 0 := by
    intro j
    have h0 : residue O' (∑ i, c i * algebraMap O O' (M i j)) = 0 := (residue_eq_zero_iff _).2 (hAj j)
    have e : residue O' (∑ i, c i * algebraMap O O' (M i j)) =
        ∑ α, algebraMap (ResidueField O) (ResidueField O') (∑ i, Λ α i * residue O (M i j)) * C α := by
      simp only [map_sum, map_mul, ← ResidueField.algebraMap_residue, hcC, Finset.sum_mul, _root_.mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h0
    exact fun α => congrFun (hCind _ h0) α

  have hΛ : ∀ α i, Λ α i = 0 := by
    intro α
    choose l hl using fun i => residue_surjective (R := O) (Λ α i)
    have hsq : ∑ i, l i * f i ∈ maximalIdeal O ^ 2 := by
      have e : ∑ i, l i * f i = ∑ j, (∑ i, l i * M i j) * x j := by
        simp only [← hM, Finset.mul_sum, Finset.sum_mul, _root_.mul_assoc]; exact Finset.sum_comm
      rw [e, sq]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ (hxm j)
      rw [← residue_eq_zero_iff, map_sum]
      simp only [map_mul, hl]
      exact hμ j α
    intro i
    rw [← hl i]
    exact (residue_eq_zero_iff _).2 (hf l hsq i)
  intro i
  rw [← residue_eq_zero_iff, hcC i]
  simp [hΛ]

section Abs

variable {k : Type u} [Field k] [CharZero k] {κ : Type u} [Field κ] [Algebra k κ]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra κ R] [IsScalarTower k κ R]
  {V : Type} [Fintype V] [DecidableEq V] {y : V → R}
  {d : ℕ} {tt : Fin d → κ} {K : Type u} [Field K] [Algebra κ K] [Algebra k K] [IsScalarTower k κ K]

theorem restrictScalarsDerivation_lie (D E : Derivation K (MvPowerSeries (V ⊕ Fin d) K) (MvPowerSeries (V ⊕ Fin d) K)) :
    restrictScalarsDerivation k ⁅D, E⁆ = ⁅restrictScalarsDerivation k D, restrictScalarsDerivation k E⁆ :=
  Derivation.ext fun f => by simp only [restrictScalarsDerivation_apply, Derivation.commutator_apply]

set_option maxHeartbeats 2000000 in

theorem taylorMap_transfers_free_involutive_isStronglyGood (hH : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y) (htt : AlgebraicIndependent k tt)
    [FiniteDimensional (transcendenceSubfield k tt) κ] [IsLocalRing R] {ρ : ℕ} (δ : Fin ρ → Derivation k R R)
    (hli : LinearIndependent R δ) (hbr : ∀ i j, ∃ c : Fin ρ → R, ⁅δ i, δ j⁆ = ∑ l, c l • δ l)
    (hSG : IsStronglyGood (Submodule.span R (Set.range δ))) (B0 : Finset V)
    (hlog : ∀ j, ∀ b ∈ B0, ∃ g, δ j (y b) = y b * g) :
    ∃ (Ps : R →+* MvPowerSeries (V ⊕ Fin d) K)
      (δh : Fin ρ → Derivation K (MvPowerSeries (V ⊕ Fin d) K) (MvPowerSeries (V ⊕ Fin d) K)),
      IsTaylorMap k y tt Ps ∧ (∀ j z, δh j (Ps z) = Ps (δ j z)) ∧
      CodimOne.ClosedForms.IsFreeInvolutiveLogModule K (B0.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Submodule.span (MvPowerSeries (V ⊕ Fin d) K) (Set.range δh)) ρ ∧
      CodimOne.ClosedForms.IsBasisOfDerivationSubmodule K (Submodule.span (MvPowerSeries (V ⊕ Fin d) K) (Set.range δh)) δh ∧
      IsStronglyGood (Submodule.span (MvPowerSeries (V ⊕ Fin d) K) (Set.range δh)) ∧
      ∀ (z : R) (w : V), Ps z ∈ Ideal.span {(X (Sum.inl w) : MvPowerSeries (V ⊕ Fin d) K)} →
        z ∈ Ideal.span {y w} := by
  classical
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  obtain ⟨Ps, hP⟩ := exists_isTaylorMap (K := K) y tt hH htt
  have hcomp : ∀ (X : Derivation k R R) (z : R), derivationExtension (y := y) (tt := tt) Ps X (Ps z) = Ps (X z) :=
    fun X z => derivationExtension_apply_taylorMap hH hP X z
  obtain ⟨hinj, hfaith⟩ := taylorMap_injective_and_faithful (tt := tt) hH hP
  set O' := MvPowerSeries (V ⊕ Fin d) K with hO'
  set δh : Fin ρ → Derivation K O' O' := fun j => derivationExtension (y := y) (tt := tt) Ps (δ j) with hδhdef
  have hδh : ∀ j z, δh j (Ps z) = Ps (δ j z) := fun j z => hcomp (δ j) z

  have hadd : ∀ X Y : Derivation k R R, derivationExtension (y := y) (tt := tt) Ps (X + Y) =
      derivationExtension (y := y) (tt := tt) Ps X + derivationExtension (y := y) (tt := tt) Ps Y := fun X Y =>
    derivation_ext_on_taylorMap_range hP _ _ fun z => by rw [hcomp, Derivation.add_apply, Derivation.add_apply, hcomp, hcomp, map_add]
  have hsmul : ∀ (a : R) (X : Derivation k R R), derivationExtension (y := y) (tt := tt) Ps (a • X) =
      Ps a • derivationExtension (y := y) (tt := tt) Ps X := fun a X =>
    derivation_ext_on_taylorMap_range hP _ _ fun z => by
      rw [hcomp, Derivation.smul_apply, Derivation.smul_apply, hcomp, smul_eq_mul, smul_eq_mul, map_mul]
  have hlie : ∀ X Y : Derivation k R R, derivationExtension (y := y) (tt := tt) Ps ⁅X, Y⁆ =
      ⁅derivationExtension (y := y) (tt := tt) Ps X, derivationExtension (y := y) (tt := tt) Ps Y⁆ := fun X Y =>
    derivation_ext_on_taylorMap_range hP _ _ fun z => by
      rw [hcomp, Derivation.commutator_apply, Derivation.commutator_apply, hcomp, hcomp, hcomp, hcomp, map_sub]

  haveI : IsRegularLocalRing R := CodimOne.Local.isRegularLocalRing_of_isHenselizationAtOrigin y hH
  haveI : IsRegularLocalRing O' := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal K (V ⊕ Fin d)).1
  letI : Algebra R O' := Ps.toAlgebra
  have halg : ∀ a : R, algebraMap R O' a = Ps a := fun a => rfl
  obtain ⟨hHL, hy, hspan, -⟩ := hH
  have hPm : ∀ a ∈ maximalIdeal R, Ps a ∈ maximalIdeal O' := by
    intro a ha
    rw [← hspan] at ha
    refine Submodule.span_induction (fun x hx => ?_) (by rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a b _ hb => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) ha
    obtain ⟨v, rfl⟩ := hx
    rw [hP.map_y]; exact (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _)
  haveI : IsLocalHom (algebraMap R O') := ⟨fun a ha => by
    by_contra hna
    exact (IsLocalRing.mem_maximalIdeal _).1 (hPm a ((IsLocalRing.mem_maximalIdeal _).2 hna)) ha⟩
  let ext : Derivation k R R → Derivation k O' O' := fun X => restrictScalarsDerivation k (derivationExtension (y := y) (tt := tt) Ps X)
  set TT := Submodule.span R (Set.range δ) with hTT
  have hext : IsDerivationExtension TT ext := by
    refine ⟨fun X _ Y _ => ?_, fun a X _ => ?_, fun X _ f => ?_, fun X _ Y _ => ?_⟩
    · simp only [ext, hadd, map_add]
    · simp only [ext, hsmul, map_smul, halg]
    · simp only [ext, restrictScalarsDerivation_apply, halg, hcomp]
    · simp only [ext, hlie]; exact restrictScalarsDerivation_lie _ _
  have hCH : ExtensionMapsIntoMaximalIdeal TT ext := by
    intro X _ hX g
    simp only [ext, restrictScalarsDerivation_apply, derivationExtension, CodimOne.PowerSeries.derivation_sum_apply]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rcases s with v | q
    · exact Ideal.mem_map_of_mem _ (hX _)
    · exact Ideal.mem_map_of_mem _ (hX _)
  have hreg0 : ∀ a : R, a ≠ 0 → IsSMulRegular O' (algebraMap R O' a) := by
    intro a ha x z hxz
    have hne : Ps a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
    exact mul_left_cancel₀ hne hxz
  have hcot : CotangentInjective R O' := by
    refine cotangentInjective_of_generators y hy hspan fun A hA => ?_
    simp only [halg, hP.map_y] at hA
    exact mem_maximalIdeal_of_linear_sum_mem_sq Sum.inl Sum.inl_injective A hA
  let Z := Module.Basis.span hli
  have hZ : ∀ i, (Z i : Derivation k R R) = δ i := fun i => by
    simp only [Z, Module.Basis.span_apply]
  haveI : Module.Free R TT := Module.Free.of_basis Z
  haveI : Module.Finite R TT := Module.Finite.of_basis Z
  have hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT := by
    refine span_lie_closed_of_lie_mem_span _ fun X hX Y hY => ?_
    obtain ⟨i, rfl⟩ := hX
    obtain ⟨j, rfl⟩ := hY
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
    have e : (fun i => ext (Z i : Derivation k R R)) = (restrictScalarsDerivation k) ∘ δh := by
      funext i; simp only [Function.comp_apply, hZ, ext]; rfl
    rw [e] at hliZ
    exact LinearIndependent.of_comp _ hliZ

  have hbrh : ∀ i j, ⁅δh i, δh j⁆ ∈ Submodule.span O' (Set.range δh) := by
    intro i j
    obtain ⟨c, hc⟩ := hbr i j
    have e : ⁅δh i, δh j⁆ = ∑ l, Ps (c l) • δh l := by
      refine derivation_ext_on_taylorMap_range hP _ _ fun z => ?_
      rw [Derivation.commutator_apply, hδh, hδh, hδh, hδh, ← map_sub, ← Derivation.commutator_apply, hc,
        CodimOne.PowerSeries.derivation_sum_apply, CodimOne.PowerSeries.derivation_sum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hδh]
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hbasis : CodimOne.ClosedForms.IsBasisOfDerivationSubmodule K (Submodule.span O' (Set.range δh)) δh := by
    refine ⟨fun j => Submodule.subset_span ⟨j, rfl⟩, fun D hD => ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O').1 hD
    refine ⟨c, hc.symm, fun c' hc' => ?_⟩
    have h0 : ∑ j, (c' j - c j) • δh j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hc', hc, sub_self]
    funext j
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hlih _ h0 j)
  refine ⟨Ps, δh, hP, hδh, ⟨?_, ⟨δh, hbasis⟩, span_lie_closed_of_lie_mem_span _ ?_⟩, hbasis, hSGh, hfaith⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmemL : δh j ∈ CodimOne.PowerSeries.logDerivations K (MvPowerSeries (V ⊕ Fin d) K)
        (fun i : ↥(B0.map ⟨Sum.inl, Sum.inl_injective⟩) => X i.1) := by
      rw [CodimOne.PowerSeries.mem_logDerivations_iff]
      rintro ⟨s, hs⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨g, hg⟩ := hlog j b hb
      have e := hδh j (y b)
      rw [hP.map_y, hg, map_mul, hP.map_y] at e
      show δh j (X (Sum.inl b)) ∈ Ideal.span {(X (Sum.inl b) : MvPowerSeries (V ⊕ Fin d) K)}
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    exact hmemL
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hbrh i j

end Abs

end Foliation.AllRanks.Local.TerminalCase
