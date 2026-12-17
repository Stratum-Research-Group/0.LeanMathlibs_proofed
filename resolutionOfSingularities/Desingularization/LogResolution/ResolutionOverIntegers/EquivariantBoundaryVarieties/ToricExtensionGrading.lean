import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.InitialTerms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

theorem toricExtensionGradingExists (k : Type u) [CommRing k] : ToricExtensionGradingExists k := by
  intro K _ _ _ j G K' _ _ _ _ μ htr hadj
  classical
  have hμ : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hmul : ∀ m m' x y, x ∈ extendedGradingPiece G μ m → y ∈ extendedGradingPiece G μ m' → x * y ∈ extendedGradingPiece G μ (m + m') := by
    intro m m' x y hx hy
    obtain ⟨a, ha, rfl⟩ := (mem_extendedGradingPiece G μ).1 hx
    obtain ⟨b, hb, rfl⟩ := (mem_extendedGradingPiece G μ).1 hy
    refine (mem_extendedGradingPiece G μ).2 ⟨a * b, ?_, ?_⟩
    · rw [init_add]; exact G.mul _ _ _ _ ha hb
    · rw [Pi.add_apply, zpow_add₀ hμ, map_mul]; ring
  have hone : (1 : K') ∈ extendedGradingPiece G μ 0 :=
    (mem_extendedGradingPiece G μ).2 ⟨1, by rw [init_zero]; exact G.one, by simp⟩
  let Bp : Submodule k K' := ⨆ m, extendedGradingPiece G μ m
  have hBmul : ∀ x ∈ Bp, ∀ y ∈ Bp, x * y ∈ Bp := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ Bp) hx (fun m x' hx' => ?_) (by simp)
      (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
    refine Submodule.iSup_induction _ (motive := fun y => x' * y ∈ Bp) hy (fun m' y' hy' => ?_) (by simp)
      (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
    exact Submodule.mem_iSup_of_mem (m + m') (hmul m m' x' y' hx' hy')
  have hup : ∀ a ∈ ⨆ l, G.pc l, algebraMap K K' a ∈ Bp := by
    intro a ha
    refine Submodule.iSup_induction _ (motive := fun a => algebraMap K K' a ∈ Bp) ha (fun l a ha => ?_) (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    exact Submodule.mem_iSup_of_mem (Fin.snoc l 0) ((mem_extendedGradingPiece G μ).2 ⟨a, by simpa using ha, by simp⟩)
  have h1B : (1 : K') ∈ Bp := Submodule.mem_iSup_of_mem 0 hone
  have hμB : μ ∈ Bp := Submodule.mem_iSup_of_mem (Fin.snoc (0 : Fin j → ℤ) 1)
    ((mem_extendedGradingPiece G μ).2 ⟨1, by simpa using G.one, by simp⟩)
  let L : IntermediateField K K' :=
    { carrier := {x | ∃ a ∈ Bp, ∃ b ∈ Bp, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, hBmul a ha c hc, b * d, hBmul b hb d hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, h1B, 1, h1B, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, add_mem (hBmul a ha d hd) (hBmul b hb c hc), b * d, hBmul b hb d hd,
          mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
      zero_mem' := ⟨0, zero_mem _, 1, h1B, one_ne_zero, by simp⟩
      algebraMap_mem' := by
        intro r
        obtain ⟨a, ha, b, hb, hb0, hr⟩ := G.frac r
        exact ⟨_, hup a ha, _, hup b hb, (map_ne_zero _).2 hb0, by rw [hr, map_div₀]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, zero_mem _, 1, h1B, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hμL : μ ∈ L := ⟨μ, hμB, 1, h1B, one_ne_zero, by simp⟩
  refine ⟨{ pc := extendedGradingPiece G μ, one := hone, mul := hmul, inv := ?_, indep := ?_, frac := ?_ }, rfl⟩
  · intro m x hx
    obtain ⟨a, ha, rfl⟩ := (mem_extendedGradingPiece G μ).1 hx
    refine (mem_extendedGradingPiece G μ).2 ⟨a⁻¹, ?_, ?_⟩
    · rw [init_neg]; exact G.inv _ _ ha
    · rw [Pi.neg_apply, zpow_neg, map_inv₀, mul_inv]
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 m hm
    have hG := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).1 G.indep
    choose! y hy hyv using fun m (h : m ∈ s) => (mem_extendedGradingPiece G μ).1 (hv m h)
    have hsum : ∑ i ∈ s, μ ^ (i (Fin.last j)) * algebraMap K K' (y i) = 0 :=
      (Finset.sum_congr rfl fun i hi => hyv i hi).trans hv0
    have hn := sum_coeff_eq_zero_of_transcendental htr hμ s (fun i => i (Fin.last j)) y hsum (m (Fin.last j))
    let sf := s.filter (fun i => i (Fin.last j) = m (Fin.last j))
    have hinj : Set.InjOn Fin.init (sf : Set (Fin (j + 1) → ℤ)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      calc a = Fin.snoc (Fin.init a) (a (Fin.last j)) := (Fin.snoc_init_self a).symm
        _ = Fin.snoc (Fin.init b) (b (Fin.last j)) := by rw [hab, ha.2, hb.2]
        _ = b := Fin.snoc_init_self b
    let w : (Fin j → ℤ) → K := fun l => y (Fin.snoc l (m (Fin.last j)))
    have hwi : ∀ i ∈ sf, w (Fin.init i) = y i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      show y (Fin.snoc (Fin.init i) (m (Fin.last j))) = y i
      rw [← hi.2, Fin.snoc_init_self]
    have hw : ∀ l ∈ sf.image Fin.init, w l ∈ G.pc l := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
      rw [hwi i hi]; exact hy i (Finset.mem_filter.1 hi).1
    have hw0 : ∑ l ∈ sf.image Fin.init, w l = 0 := by
      rw [Finset.sum_image hinj]
      exact (Finset.sum_congr rfl fun i hi => hwi i hi).trans hn
    have hmf : m ∈ sf := Finset.mem_filter.2 ⟨hm, rfl⟩
    have h0 := hG _ w hw hw0 (Fin.init m) (Finset.mem_image.2 ⟨m, hmf, rfl⟩)
    rw [hwi m hmf] at h0
    rw [← hyv m hm, h0, map_zero, mul_zero]
  · intro x
    have h1 : IntermediateField.adjoin K {μ} ≤ L := IntermediateField.adjoin_simple_le_iff.2 hμL
    rw [hadj] at h1
    exact h1 IntermediateField.mem_top

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
