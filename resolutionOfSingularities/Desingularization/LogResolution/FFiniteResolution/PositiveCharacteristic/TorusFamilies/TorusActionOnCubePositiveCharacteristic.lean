import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BaseTorusEmbedding
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
universe u

theorem torusActsOnCube_of_finiteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : TorusActsOnCube k := by
  intro A B i ι _ v N hc
  classical
  obtain ⟨hB, σ, e, hτ, hv, τB⟩ := exists_expansion_compatible_of_isCube A B i v N hc
  refine ⟨fun f S hS d => ?_, fun R m ⟨u, hu, hu1, hm⟩ => ?_, ?_⟩
  · rw [hτ]
    exact coeff_map_rename_mem_image i.toRingHom e _ (S : Set A.K) S.zero_mem hS d
  · refine ⟨map i.toRingHom (rename e u), fun d => ?_, ?_, ?_⟩
    · obtain ⟨x, hx, hx'⟩ := coeff_map_rename_mem_image i.toRingHom e u (R : Set A.K) R.zero_mem hu d
      exact Subalgebra.mem_map.mpr ⟨x, hx, hx'⟩
    · rw [constantCoeff_map, constantCoeff_rename, hu1, map_one]
    · rw [hτ, hm, map_mul, map_mul, rename_C, map_C]
      rfl
  · let s : ι → Fin B.c.tor.N := fun a => Fin.cast hB.symm (σ.symm (Sum.inr a))
    refine ⟨s, fun a b h => by simpa [s] using h, fun a => ?_⟩
    rw [τB _ _ (hv a)]
    congr 1
    have hfun : (fun b : Fin B.c.tor.N =>
        Sum.elim (0 : Fin A.j → ℤ) (Pi.single a (1 : ℤ)) (σ (Fin.cast hB b))) =
        (Pi.single (s a) 1 : Fin B.c.tor.N → ℤ) := by
      funext b
      by_cases hb : b = s a
      · subst hb
        simp [s]
      · rw [Pi.single_apply, if_neg hb]
        rcases h : σ (Fin.cast hB b) with a' | a'
        · rfl
        · simp only [Sum.elim_inr, Pi.single_apply]
          rw [if_neg]
          rintro rfl
          apply hb
          simp only [s]
          rw [← h, Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [hfun, character_single]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
