import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BaseAdjoinVars
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranscendenceDegreeAdd
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem LocalRingAtCenter.exists_logRegularLocalRing_adjoin_vars (hB : SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K']
    {η : SeminormPoint k K} {η' : SeminormPoint k K'} (C : LogRegularLocalRing η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPureTranscendentalBy i v → IsRestriction i η' η → (∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : LogRegularLocalRing η') (hr : C'.r = C.r + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = Fin.append (fun b => i (C.x b)) v (Fin.cast hr a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a)) := by
  intro K _ _ K' _ _ η η' C i s v hV hres hv
  let C' : LogRegularLocalRing η' :=
    { r := C.r + s, c := C.c, d := C.d, R := LocalRingAtCenter.localRingAtCenter C hres hv,
      x := Fin.append (fun b => i (C.x b)) v, y := fun a => i (C.y a), W := fun a => i (C.W a),
      pt := LocalRingAtCenter.isPoint_localRingAtCenter C hres hv hB hV
      cen := LocalRingAtCenter.hasCenter_localRingAtCenter C hres hv hB
      x_ne := fun j => by
        refine Fin.addCases (fun b => ?_) (fun a => ?_) j
        · simp only [Fin.append_left]; exact (map_ne_zero i).2 (C.x_ne b)
        · simp only [Fin.append_right]; exact (hv a).1.2.1
      maxl := LocalRingAtCenter.nonUnitsIn_localRingAtCenter_eq_spanIn C hres hv hB
      res := LocalRingAtCenter.isResiduePBasisLift_localRingAtCenter C hres hv hB
      dim := by
        have hess : ∀ {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L}, IsPoint R →
            Algebra.EssFiniteType k L := fun {L _ _ R} h => by
          obtain ⟨A, hA, -⟩ := h; exact Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hA.1 hA.2.1
        haveI := hess C.pt
        haveI := hess (LocalRingAtCenter.isPoint_localRingAtCenter C hres hv hB hV)
        have e : Algebra.trdeg k K' = ((s : ℕ) : Cardinal) + Algebra.trdeg k K := by
          rw [LocalRingAtCenter.trdeg_eq_add_of_isPureTranscendentalBy i v hV, add_comm]
        have := ((Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add e).2 C.dim
        rwa [show s + (C.r + C.c + C.d) = C.r + s + C.c + C.d by ring] at this }
  refine ⟨C', rfl, rfl, rfl, (hB.spec_iff.1 (LocalRingAtCenter.localRingAtCenter_mem_spec C hres hv)).2, fun a => by simp [C'],
    fun a => by simp [C'], fun a => by simp [C']⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
