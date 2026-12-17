import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.PrincipalizationOfFamilies
import Desingularization.CubePatching.CubeJoin
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CoordinateGeneration
open Set Desingularization.Patching Desingularization.Patching.UniformizationData
variable {G : Desingularization.Patching.UniformizationData}

def IsGeneratedByCoordinates {n} (J : G.LogFunctionIndex n) : Prop := ∀ S : G.LogFunctionIndex n → Prop, Desingularization.Patching.UniformizationData.IsClosedUnderOperations S → (∀ l, S (G.crd n l)) → S J

theorem isClosedUnderOperations_isGeneratedByCoordinates (n) : Desingularization.Patching.UniformizationData.IsClosedUnderOperations (fun J : G.LogFunctionIndex n => IsGeneratedByCoordinates J) where
  one := fun _ hS _ => hS.one
  pi := fun _ hS _ => hS.pi
  mul ha hb := fun S hS hc => hS.mul (ha S hS hc) (hb S hS hc)
  sup ha hb := fun S hS hc => hS.sup (ha S hS hc) (hb S hS hc)
  pow q ha := fun S hS hc => hS.pow q (ha S hS hc)

theorem isGeneratedByCoordinates_coord (n) (l : Fin n) : IsGeneratedByCoordinates (G.crd n l) := fun _ _ hc => hc l

theorem isClosedUnderOperations_isSeenByAll (n) : Desingularization.Patching.UniformizationData.IsClosedUnderOperations (fun J : G.LogFunctionIndex n => Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAll J) where
  one := Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAll.one n
  pi := Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAll.uniformizer n
  mul ha hb := ha.mul hb
  sup ha hb := ha.sup hb
  pow q ha := ha.pow q

theorem IsGeneratedByCoordinates.isSeenByAll {n} {J : G.LogFunctionIndex n} (h : IsGeneratedByCoordinates J) : Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAll J := h _ (isClosedUnderOperations_isSeenByAll n) (Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAll.coord n)

theorem IsGeneratedByCoordinates.mem_seenLocus_pullback {n} {J : G.LogFunctionIndex (n+1)} (h : IsGeneratedByCoordinates J) {s : G.Str (n+2)} {u : G.L (n+2)}
    (hu : u ∈ G.See s (G.one (n+2))) : u ∈ G.See s (G.pull J) :=
  h (fun J => u ∈ G.See s (G.pull J)) (Desingularization.Patching.UniformizationData.isClosedUnderOperations_seenLocus_pullback hu)
    (fun l => by rw [← G.crd_cast]; exact G.see_crd s _ hu)

theorem SeenByAllFunction.isSeenByAllFunction {n} {φ : G.QFunction n} (h : Desingularization.Patching.UniformizationData.QFunction.NumDenMem (fun J => IsGeneratedByCoordinates J) φ) : Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAllFunction φ := ⟨h.1.isSeenByAll, h.2.isSeenByAll⟩

theorem exists_qFunction_min {n} {S : G.LogFunctionIndex n → Prop} (hS : Desingularization.Patching.UniformizationData.IsClosedUnderOperations S) {ι : Type*} (φ : ι → G.QFunction n) (T : Finset ι)
    (hT : T.Nonempty) :
    ∃ ψ : G.QFunction n, ((∀ l ∈ T, Desingularization.Patching.UniformizationData.QFunction.NumDenMem S (φ l)) → Desingularization.Patching.UniformizationData.QFunction.NumDenMem S ψ) ∧
      ∀ w, (∀ l ∈ T, ψ.logAbs w ≤ (φ l).logAbs w) ∧ ∃ l ∈ T, ψ.logAbs w = (φ l).logAbs w := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨φ a, fun h => h a (by simp), fun w => by simp⟩
  | cons a T ha hT ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    refine ⟨(φ a).min ψ, fun h => Desingularization.Patching.UniformizationData.QFunction.NumDenMem.min hS (h a (by simp)) (h1 fun l hl => h l (by simp [hl])),
      fun w => ?_⟩
    rw [Desingularization.Patching.UniformizationData.QFunction.logAbs_min]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Finset.mem_cons.1 hl with rfl | hl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans ((h2 w).1 l hl)
    · obtain ⟨l, hl, e⟩ := (h2 w).2
      rcases min_choice ((φ a).logAbs w) (ψ.logAbs w) with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨l, by simp [hl], h.trans e⟩

theorem exists_slicing_qFunction {n} (ψ : G.QFunction n) (hψ : Desingularization.Patching.UniformizationData.QFunction.NumDenMem (fun J => IsGeneratedByCoordinates J) ψ) {α β f : ℝ} (h1 : -1 < α) (h2 : α < β)
    (h3 : β < 0) (hf : 0 < f) :
    ∃ m : G.QFunction n, Desingularization.Patching.UniformizationData.QFunction.NumDenMem (fun J => IsGeneratedByCoordinates J) m ∧ (∀ u, -1 < m.logAbs u ∧ m.logAbs u < 0) ∧
      (∀ u, ψ.logAbs u ≤ f/3 → m.logAbs u ≤ α) ∧ ∀ u, 2*f/3 ≤ ψ.logAbs u → β ≤ m.logAbs u := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn h1
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h3
  obtain ⟨A, hA⟩ := exists_rat_gt (3 * ((b:ℝ) - a) / f)
  have hA0 : (0:ℝ) < A := lt_trans (div_pos (by linarith) hf) hA
  have hA' : 3 * ((b:ℝ) - a) < A * f := by rwa [div_lt_iff₀ hf] at hA
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show (b:ℝ) - A * (2*f/3) < a - A * (f/3) by linarith)
  have hc := isClosedUnderOperations_isGeneratedByCoordinates (G := G) n
  refine ⟨((ψ.ratPow A).mul (Desingularization.Patching.UniformizationData.QFunction.const G n c)).median a b,
    Desingularization.Patching.UniformizationData.QFunction.NumDenMem.median hc (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.mul hc (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.ratPow hc hψ A) (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.const hc c)) a b, fun u => ?_,
    fun u hu => ?_, fun u hu => ?_⟩ <;> simp only [Desingularization.Patching.UniformizationData.QFunction.logAbs_median, Desingularization.Patching.UniformizationData.QFunction.logAbs_mul, Desingularization.Patching.UniformizationData.QFunction.logAbs_ratPow, Desingularization.Patching.UniformizationData.QFunction.logAbs_const]
  · exact ⟨lt_of_lt_of_le ha1 (le_max_left _ _),
      max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) hb2)⟩
  · have := mul_le_mul_of_nonneg_left hu hA0.le
    exact max_le ha2.le (le_trans (min_le_left _ _) (by linarith))
  · have := mul_le_mul_of_nonneg_left hu hA0.le
    exact le_max_of_le_right (le_min (by linarith) hb1.le)

theorem exists_qFunction_sublevel_cube_subset {K₀ : Set (G.L 0)} (hK : IsCompact K₀) (B : Desingularization.Patching.UniformizationData.LogBox) (i) {U : Set (G.L (i+1))} (hU : IsOpen U)
    (h : Desingularization.Patching.UniformizationData.cubeBoundary K₀ B (i+1) ⊆ U) :
    ∃ (ψ : G.QFunction (i+1)) (f₀ : ℝ), 0 < f₀ ∧ Desingularization.Patching.UniformizationData.QFunction.NumDenMem (fun J => IsGeneratedByCoordinates J) ψ ∧ Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube K₀ B (i+1)) ψ f₀ ⊆ U ∧
      ∀ u ∈ Desingularization.Patching.UniformizationData.cubeBoundary K₀ B (i+1), ψ.logAbs u ≤ 0 := by
  set x : Fin (i+1) → G.L (i+1) → ℝ := fun l => G.lg (G.crd (i+1) l) with hx
  obtain ⟨d, hd, hd'⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_pos_forall_of_finite (fun (l : Fin (i+1)) e => 2 * e ≤ B.hi l - B.lo l ∧
      ∀ u ∈ Desingularization.Patching.UniformizationData.cube K₀ B (i+1), min (x l u - B.lo l) (B.hi l - x l u) < e → u ∈ U) (by
    intro l
    obtain ⟨d, h1, h2⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_pos_lt_mem_of_isCompact (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isCompact_cube hK B (i+1)) hU
      (f := fun u => min (x l u - B.lo l) (B.hi l - x l u))
      (((G.lg_cont _).sub continuous_const).min (continuous_const.sub (G.lg_cont _))) (by
        intro u hu h'
        refine h ((Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cubeBoundary_iff _ _ _ _).2 ⟨hu, l, ?_⟩)
        have := ((Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_iff _ _ _ _).1 hu).2 l
        rcases min_le_iff.1 h' with h' | h'
        · left; simp only [hx] at h'; linarith [this.1]
        · right; simp only [hx] at h'; linarith [this.2])
    have := (B.h l).2.1
    refine ⟨min d ((B.hi l - B.lo l) / 2), lt_min h1 (by linarith), fun e _ he => ⟨?_, fun u hu h' => ?_⟩⟩
    · linarith [he.trans (min_le_right _ _)]
    · exact h2 u hu (h'.trans_le (he.trans (min_le_left _ _))))
  have ha : ∀ l : ℕ, ∃ a : ℚ, B.lo l < a ∧ (a:ℝ) < B.lo l + d / 2 := fun l => exists_rat_btwn (by linarith)
  have hb : ∀ l : ℕ, ∃ a : ℚ, B.hi l - d / 2 < a ∧ (a:ℝ) < B.hi l := fun l => exists_rat_btwn (by linarith)
  choose a ha1 ha2 using ha
  choose b hb1 hb2 using hb
  have hc := isClosedUnderOperations_isGeneratedByCoordinates (G := G) (i+1)
  have hφ : ∀ l : Fin (i+1), ∃ φ : G.QFunction (i+1), Desingularization.Patching.UniformizationData.QFunction.NumDenMem (fun J => IsGeneratedByCoordinates J) φ ∧
      ∀ u, φ.logAbs u = min (x l u - a l) (b l - x l u) := by
    intro l
    have h0 := Desingularization.Patching.UniformizationData.QFunction.NumDenMem.ofQIdeal hc (isGeneratedByCoordinates_coord (G := G) (i+1) l)
    refine ⟨((Desingularization.Patching.UniformizationData.QFunction.ofQIdeal (G.crd (i+1) l)).mul (Desingularization.Patching.UniformizationData.QFunction.const G _ (-a l))).min
      ((Desingularization.Patching.UniformizationData.QFunction.const G _ (b l)).mul (Desingularization.Patching.UniformizationData.QFunction.ofQIdeal (G.crd (i+1) l)).inv),
      Desingularization.Patching.UniformizationData.QFunction.NumDenMem.min hc (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.mul hc h0 (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.const hc _)) (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.mul hc (Desingularization.Patching.UniformizationData.QFunction.NumDenMem.const hc _) h0.inv),
      fun u => ?_⟩
    simp only [Desingularization.Patching.UniformizationData.QFunction.logAbs_min, Desingularization.Patching.UniformizationData.QFunction.logAbs_mul, Desingularization.Patching.UniformizationData.QFunction.logAbs_ofQIdeal, Desingularization.Patching.UniformizationData.QFunction.logAbs_const, Desingularization.Patching.UniformizationData.QFunction.logAbs_inv, hx]
    push_cast
    congr 1
  choose φ hφ1 hφ2 using hφ
  obtain ⟨ψ, h1, h2⟩ := exists_qFunction_min hc φ Finset.univ Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_true_left, hφ2, le_min_iff] at h2
  refine ⟨ψ, d / 2, by linarith, h1 fun l _ => hφ1 l, ?_, ?_⟩
  · rintro u ⟨hu, h'⟩
    obtain ⟨l, e⟩ := (h2 u).2
    refine (hd' l).2 u hu ?_
    rw [e] at h'
    rcases min_le_iff.1 h' with h' | h'
    · exact (min_le_left _ _).trans_lt (by linarith [ha2 l])
    · exact (min_le_right _ _).trans_lt (by linarith [hb1 l])
  · intro u hu
    obtain ⟨-, l, h' | h'⟩ := (Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cubeBoundary_iff _ _ _ _).1 hu
    · have := ((h2 u).1 l).1; simp only [hx] at this; linarith [ha1 l]
    · have := ((h2 u).1 l).2; simp only [hx] at this; linarith [hb2 l]

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CoordinateGeneration
