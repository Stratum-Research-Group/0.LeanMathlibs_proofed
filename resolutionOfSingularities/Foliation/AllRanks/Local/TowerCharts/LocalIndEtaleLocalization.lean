import Foliation.AllRanks.Local.TowerCharts.TowerLocContainsOsharp
import Foliation.Curves.LocalToGlobal.EssEtaleBaseChange
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem ev_ne_zero_of_isUnit_of_le_Osh (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (x : H)
    (hx : IsUnit x) : S.residueEval (x : E) ≠ 0 := by
  obtain ⟨u, rfl⟩ := hx
  have e := hS.residueEval_mul _ (hHO (u : H).2) _ (hHO (↑u⁻¹ : H).2)
  have h1 : ((u : H) : E) * ((↑u⁻¹ : H) : E) = 1 := by
    rw [← Subalgebra.coe_mul, u.mul_inv]; rfl
  rw [h1, StrictHenselianSetting.ev_one_of_isStdRg hS] at e
  intro h0; rw [h0, zero_mul] at e; exact one_ne_zero e

theorem isUnit_locAt_Pn_of_ev_ne_zero (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (x : localizationAt H S.residueEvalKernel)
    (hx : S.residueEval (x : E) ≠ 0) : IsUnit x := by
  have hx0 : (x : E) ≠ 0 := fun h => hx (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
  exact IsUnit.of_mul_eq_one (⟨_, inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hHO x.2 hx⟩ : localizationAt H S.residueEvalKernel)
    (Subtype.ext (mul_inv_cancel₀ hx0))

theorem localIndEtale_locAt_Pn (hS : S.IsStandardRings) {P R : Subalgebra k E} (hPR : P ≤ R) (hRO : R ≤ S.strictHenselization)
    [IsNoetherianRing (localizationAt P S.residueEvalKernel)]
    (h : @LocalIndEtale P R _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra) :
    @LocalIndEtale (localizationAt P S.residueEvalKernel) (localizationAt R S.residueEvalKernel) _ _
      (Subalgebra.inclusion (localizationAt_mono_left hPR S.residueEvalKernel)).toRingHom.toAlgebra := by
  classical
  have hPO : P ≤ S.strictHenselization := hPR.trans hRO
  letI iPR : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  obtain ⟨-, ι, Rα, hdir, hcov, hR⟩ := h

  let Sα : ι → Subalgebra k E := fun i => ((Rα i).restrictScalars k).map R.val
  have hSR : ∀ i, Sα i ≤ R := by
    intro i x hx
    obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact y.2
  have hPS : ∀ i, P ≤ Sα i := by
    intro i p hp
    exact Subalgebra.mem_map.2 ⟨⟨p, hPR hp⟩, (Rα i).algebraMap_mem (⟨p, hp⟩ : P), rfl⟩
  have hSO : ∀ i, Sα i ≤ S.strictHenselization := fun i => (hSR i).trans hRO
  have hmemS : ∀ i (y : R), y ∈ Rα i → (y : E) ∈ Sα i := fun i y hy => Subalgebra.mem_map.2 ⟨y, hy, rfl⟩

  have hES : ∀ i, @EssentiallyEtale P (Sα i) _ _ (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra := by
    intro i
    letI : Algebra P (Sα i) := (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra
    have e : Rα i ≃ₐ[P] Sα i :=
      { toFun := fun x => ⟨((x : R) : E), hmemS i x x.2⟩
        invFun := fun y => ⟨⟨y, hSR i y.2⟩, by
          obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 y.2
          have : (⟨(y : E), hSR i y.2⟩ : R) = z := Subtype.ext hzy.symm
          rw [this]; exact hz⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (hR i).2 e

  let T : ι → Subalgebra k E := fun i => localizationAt (Sα i) S.residueEvalKernel
  have hTR : ∀ i, T i ≤ localizationAt R S.residueEvalKernel := fun i => localizationAt_mono_left (hSR i) S.residueEvalKernel
  have hPT : ∀ i, localizationAt P S.residueEvalKernel ≤ T i := fun i => localizationAt_mono_left (hPS i) S.residueEvalKernel
  letI iPl : Algebra P (localizationAt P S.residueEvalKernel) := (Subalgebra.inclusion (le_localizationAt_Pn_of_isStdRg hS P)).toRingHom.toAlgebra
  haveI hlocP := isLocalizationAtPrime_evKernelIdeal_of_between hS hPO (le_localizationAt_Pn_of_isStdRg hS P) le_rfl
    (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hPO (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)
  haveI : Algebra.FormallyEtale P (localizationAt P S.residueEvalKernel) :=
    Algebra.FormallyEtale.of_isLocalization (evKernelIdeal hS P hPO).primeCompl
  have hET : ∀ i, @EssentiallyEtale (localizationAt P S.residueEvalKernel) (T i) _ _ (Subalgebra.inclusion (hPT i)).toRingHom.toAlgebra := by
    intro i
    letI iST : Algebra (Sα i) (T i) := (Subalgebra.inclusion (le_localizationAt_Pn_of_isStdRg hS (Sα i))).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (T i) (evKernelIdeal hS (Sα i) (hSO i)) :=
      isLocalizationAtPrime_evKernelIdeal_of_between hS (hSO i) (le_localizationAt_Pn_of_isStdRg hS _) le_rfl
        (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (hSO i) (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)
    have h1 : EssentiallyEtale (Sα i) (T i) := essentiallyEtale_of_isLocalization_atPrime (evKernelIdeal hS (Sα i) (hSO i))
    letI iPS : Algebra P (Sα i) := (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra
    letI iPT : Algebra P (T i) := (Subalgebra.inclusion ((le_localizationAt_Pn_of_isStdRg hS P).trans (hPT i))).toRingHom.toAlgebra
    haveI : IsScalarTower P (Sα i) (T i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h2 : EssentiallyEtale P (T i) := essentiallyEtaleTrans P (Sα i) (T i) (hES i) h1
    letI ilT : Algebra (localizationAt P S.residueEvalKernel) (T i) := (Subalgebra.inclusion (hPT i)).toRingHom.toAlgebra
    haveI : IsScalarTower P (localizationAt P S.residueEvalKernel) (T i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact essentiallyEtale_of_formallyUnramified_base h2

  letI iPR' : Algebra (localizationAt P S.residueEvalKernel) (localizationAt R S.residueEvalKernel) :=
    (Subalgebra.inclusion (localizationAt_mono_left hPR S.residueEvalKernel)).toRingHom.toAlgebra
  let Rα' : ι → Subalgebra (localizationAt P S.residueEvalKernel) (localizationAt R S.residueEvalKernel) := fun i =>
    { carrier := {x | (x : E) ∈ T i}
      mul_mem' := fun hx hy => (T i).mul_mem hx hy
      add_mem' := fun hx hy => (T i).add_mem hx hy
      algebraMap_mem' := fun p => hPT i p.2 }
  have hmono : ∀ i j, Rα i ≤ Rα j → Rα' i ≤ Rα' j := by
    intro i j hij x hx
    refine localizationAt_mono_left ?_ S.residueEvalKernel hx
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
    exact hmemS j z (hij hz)
  refine ⟨⟨fun x hx => isUnit_locAt_Pn_of_ev_ne_zero hS hPO x
      (ev_ne_zero_of_isUnit_of_le_Osh hS (localizationAt_Pn_le_Osh_of_isStdRg hS hRO) _ hx)⟩, ι, Rα', ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · intro i j
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, hmono i l hil, hmono j l hjl⟩
  · intro r
    obtain ⟨a, ha, b, hb, hb0, hr⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS hRO r.2
    obtain ⟨i, hi⟩ := hcov ⟨a, ha⟩
    obtain ⟨j, hj⟩ := hcov ⟨b, hb⟩
    obtain ⟨l, hil, hjl⟩ := hdir i j
    refine ⟨l, ?_⟩
    show (r : E) ∈ T l
    rw [hr]
    exact div_mem_localizationAt_Pn_ringPart (hmemS l _ (hil hi)) (hmemS l _ (hjl hj)) hb0
  · refine ⟨fun x hx => ?_⟩
    have h0 : S.residueEval ((x : localizationAt R S.residueEvalKernel) : E) ≠ 0 := ev_ne_zero_of_isUnit_of_le_Osh hS (localizationAt_Pn_le_Osh_of_isStdRg hS hRO) _ hx
    have hx0 : ((x : localizationAt R S.residueEvalKernel) : E) ≠ 0 := fun h => h0 (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
    have hinv : ((x : localizationAt R S.residueEvalKernel) : E)⁻¹ ∈ T i := inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (hSO i) x.2 h0
    exact IsUnit.of_mul_eq_one (⟨⟨_, hTR i hinv⟩, hinv⟩ : Rα' i)
      (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hx0)))
  · letI ilT : Algebra (localizationAt P S.residueEvalKernel) (T i) := (Subalgebra.inclusion (hPT i)).toRingHom.toAlgebra
    have e : T i ≃ₐ[localizationAt P S.residueEvalKernel] Rα' i :=
      { toFun := fun t => ⟨⟨t, hTR i t.2⟩, t.2⟩
        invFun := fun x => ⟨x, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (hET i) e

end Foliation.AllRanks.Local.TowerCharts
