import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroRootGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.InitialTerms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorHomogeneousCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExtendedGrading
section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']
variable {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'}

theorem last_smul_snoc_add_snoc_init (m : Fin (j + 1) → ℤ) :
    (m (Fin.last j)) • (Fin.snoc (0 : Fin j → ℤ) (1 : ℤ) : Fin (j + 1) → ℤ) + Fin.snoc (Fin.init m) 0 = m := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, Fin.init]

theorem extendedGradingPiece_le (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (m : Fin (j + 1) → ℤ) : extendedGradingPiece G T m ≤ G'.pc m := by
  intro w hw
  obtain ⟨c, hc, rfl⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 hw
  have h := G'.mul _ _ _ _ (zpow_mem_piece hTd (m (Fin.last j))) (hup _ _ hc)
  rwa [last_smul_snoc_add_snoc_init] at h

theorem extendedGradingPiece_mul_le (hT0 : T ≠ 0) (m m' : Fin (j + 1) → ℤ) :
    extendedGradingPiece G T m * extendedGradingPiece G T m' ≤ extendedGradingPiece G T (m + m') := by
  rw [Submodule.mul_le]
  intro a ha b hb
  obtain ⟨c, hc, rfl⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 ha
  obtain ⟨c', hc', rfl⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 hb
  refine (CubeExtension.mem_extendedGradingPiece G T).2 ⟨c * c', G.mul _ _ _ _ hc hc', ?_⟩
  rw [Pi.add_apply, zpow_add₀ hT0, map_mul]
  ring

variable (G T) in
def extendedGradedSum : Submodule k K' := ⨆ m, extendedGradingPiece G T m

theorem mul_mem_extendedGradedSum (hT0 : T ≠ 0) {a b : K'} (ha : a ∈ extendedGradedSum G T) (hb : b ∈ extendedGradedSum G T) : a * b ∈ extendedGradedSum G T := by
  have : extendedGradedSum G T * extendedGradedSum G T ≤ extendedGradedSum G T := by
    unfold extendedGradedSum
    rw [Submodule.iSup_mul]
    refine iSup_le fun m => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun m' => (extendedGradingPiece_mul_le hT0 m m').trans (le_iSup (extendedGradingPiece G T) (m + m'))
  exact this (Submodule.mul_mem_mul ha hb)

theorem pow_mul_algebraMap_mem_extendedGradedSum {l : Fin j → ℤ} {c : K} (hc : c ∈ G.pc l) (n : ℕ) : T ^ n * algebraMap K K' c ∈ extendedGradedSum G T :=
  Submodule.mem_iSup_of_mem _ (RadiusTorsor.pow_mul_algebraMap_mem_extendedGradingPiece n hc)

theorem algebraMap_mem_extendedGradedSum {c : K} (hc : c ∈ ⨆ l, G.pc l) : algebraMap K K' c ∈ extendedGradedSum G T := by
  refine Submodule.iSup_induction (fun l => G.pc l) (motive := fun c => algebraMap K K' c ∈ extendedGradedSum G T) hc
    (fun l x hx => ?_) ?_ (fun x y hx hy => ?_)
  · simpa using pow_mul_algebraMap_mem_extendedGradedSum (T := T) hx 0
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hx hy
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']
variable {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'}

theorem exists_ne_zero_mul_mem_extendedGradedSum (hT0 : T ≠ 0) (hTa : IntermediateField.adjoin K {T} = ⊤) (y : K') :
    ∃ z ∈ extendedGradedSum G T, z ≠ 0 ∧ y * z ∈ extendedGradedSum G T := by
  have one_mem : (1 : K') ∈ extendedGradedSum G T := by simpa using pow_mul_algebraMap_mem_extendedGradedSum (T := T) G.one 0
  let L : Subalgebra K K' :=
    { carrier := {y | ∃ z ∈ extendedGradedSum G T, z ≠ 0 ∧ y * z ∈ extendedGradedSum G T}
      mul_mem' := by
        rintro a b ⟨z, hz, hz0, haz⟩ ⟨z', hz', hz0', hbz⟩
        refine ⟨z * z', mul_mem_extendedGradedSum hT0 hz hz', mul_ne_zero hz0 hz0', ?_⟩
        have := mul_mem_extendedGradedSum hT0 haz hbz
        convert this using 1; ring
      one_mem' := ⟨1, one_mem, one_ne_zero, by rw [one_mul]; exact one_mem⟩
      add_mem' := by
        rintro a b ⟨z, hz, hz0, haz⟩ ⟨z', hz', hz0', hbz⟩
        refine ⟨z * z', mul_mem_extendedGradedSum hT0 hz hz', mul_ne_zero hz0 hz0', ?_⟩
        have := add_mem (mul_mem_extendedGradedSum hT0 haz hz') (mul_mem_extendedGradedSum hT0 hbz hz)
        convert this using 1; ring
      zero_mem' := ⟨1, one_mem, one_ne_zero, by rw [zero_mul]; exact zero_mem _⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac c
        refine ⟨algebraMap K K' b, algebraMap_mem_extendedGradedSum hb, by simpa using hb0, ?_⟩
        rw [← map_mul, div_mul_cancel₀ _ hb0]; exact algebraMap_mem_extendedGradedSum ha }
  let L' := L.toIntermediateField (fun a ha => by
    obtain ⟨z, hz, hz0, haz⟩ := ha
    by_cases ha0 : a = 0
    · exact ⟨1, one_mem, one_ne_zero, by rw [ha0, inv_zero, zero_mul]; exact zero_mem _⟩
    · exact ⟨a * z, haz, mul_ne_zero ha0 hz0, by rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]; exact hz⟩)
  have hT : T ∈ L' := by
    show T ∈ L
    exact ⟨1, one_mem, one_ne_zero, by rw [mul_one]; simpa using pow_mul_algebraMap_mem_extendedGradedSum (T := T) G.one 1⟩
  have hle : IntermediateField.adjoin K {T} ≤ L' := IntermediateField.adjoin_simple_le_iff.2 hT
  rw [hTa] at hle
  exact hle (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField K K'))

theorem exists_algebraMap_eq_of_mem_piece_snoc_zero (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (hT0 : T ≠ 0) {l : Fin j → ℤ} {x : K'} (hx : x ∈ G'.pc (Fin.snoc l 0))
    {z : K'} (hz : z ∈ extendedGradedSum G T) (hz0 : z ≠ 0) (hy : x * z ∈ extendedGradedSum G T) : ∃ f : K, algebraMap K K' f = x := by
  classical
  obtain ⟨fz, hfz, hfzs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hz
  obtain ⟨fy, hfy, hfys⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy
  set e : Fin (j + 1) → ℤ := Fin.snoc l 0 with he
  set s := fz.support.image (· + e) ∪ fy.support with hs
  have hv : ∀ m ∈ s, x * fz (m - e) ∈ G'.pc m ∧ fy m ∈ G'.pc m := by
    intro m _
    refine ⟨?_, extendedGradingPiece_le hup hTd _ (hfy m)⟩
    have h := G'.mul _ _ _ _ hx (extendedGradingPiece_le hup hTd _ (hfz (m - e)))
    have e2 : e + (m - e) = m := by abel
    rwa [e2] at h
  have h1 : ∑ m ∈ s, fz (m - e) = z := by
    rw [← hfzs, Finsupp.sum]
    rw [← Finset.sum_subset Finset.subset_union_left (fun m _ hm => ?_)]
    · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      simp
    · have : m - e ∉ fz.support := fun h => hm (Finset.mem_image.2 ⟨m - e, h, by abel⟩)
      simpa using this
  have h2 : ∑ m ∈ s, fy m = x * z := by
    rw [← hfys, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_right (fun m _ hm => by simpa using hm)).symm
  have hsum : ∑ m ∈ s, x * fz (m - e) = ∑ m ∈ s, fy m := by rw [← Finset.mul_sum, h1, h2]
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq G'.pc).1 G'.indep s _ _ hv hsum
  obtain ⟨m', hm'⟩ : ∃ m', fz m' ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    rw [← hfzs, Finsupp.sum]
    exact Finset.sum_eq_zero fun m _ => h m
  have hm's : m' + e ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hm'))
  have key := heq _ hm's
  rw [add_sub_cancel_right] at key
  obtain ⟨ζ, -, hζ⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 (hfz m')
  obtain ⟨η, -, hη⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 (hfy (m' + e))
  rw [← hζ, ← hη] at key
  have hlast : (m' + e) (Fin.last j) = m' (Fin.last j) := by simp [he]
  rw [hlast] at key
  have hT' : T ^ (m' (Fin.last j)) ≠ 0 := zpow_ne_zero _ hT0
  have hζ0 : algebraMap K K' ζ ≠ 0 := by intro h; apply hm'; rw [← hζ, h, mul_zero]
  refine ⟨η / ζ, ?_⟩
  rw [map_div₀, div_eq_iff hζ0]
  refine mul_left_cancel₀ hT' ?_
  rw [← key]; ring
end
end ExtendedGrading

variable (k : Type u) [CommRing k]

theorem gradingWeightZeroMemRange : GradingWeightZeroMemRange k := by
  intro K K' _ _ _ _ _ _ j G G' T hTt hTa hup hTd l x hx
  have hT0 : T ≠ 0 := fun h => hTt (h ▸ isAlgebraic_zero)
  obtain ⟨z, hz, hz0, hxz⟩ := ExtendedGrading.exists_ne_zero_mul_mem_extendedGradedSum (G := G) hT0 hTa x
  exact ExtendedGrading.exists_algebraMap_eq_of_mem_piece_snoc_zero hup hTd hT0 hx hz hz0 hxz
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
