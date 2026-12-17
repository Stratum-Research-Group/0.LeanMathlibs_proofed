import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedTranslation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Fact (ringExpChar Ω).Prime]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

omit [Fact (ringExpChar Ω).Prime] in
theorem hasSum_ite_zero_mul_pow (v Y : Ω) : HasSum (fun e : ℕ => (if e = 0 then v else 0) * Y ^ e) v := by
  convert hasSum_ite_eq 0 v using 1
  funext e
  split_ifs with h <;> simp [h]

theorem isTranslationAutomorphism_extendedTranslation [CompleteSpace Ω] (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z : Ω} {j : Fin N} {Φ : IsometricAutFixing L a} {Φ' : IsometricAutFixing (adjoinFamily L b) a}
    (ha : IsGaussPoint (normValuation Ω) (adjoinFamily L b).val a 1) (hΦ : IsTranslationAutomorphism A z j Φ) (hzL : ∃ f : L, (f : Ω) = z) (hz : ‖z‖ < 1)
    (hΦΦ : ∀ f ∈ L, Φ'.g f = Φ.g f) (hb : ∀ i, Φ'.g (b i) = b i) :
    IsTranslationAutomorphism (extendedTranslation A hr hG hr1) z j Φ' := by
  set T := extendedTaylorAlgHom A.τ hr hG A.τ0 with hT
  set Y := z * a j with hYdef
  have haj : ‖a j‖ = 1 := by
    have := ha.1 j
    simp only [Pi.one_apply] at this
    exact normValuation_eq_one_iff.1 this
  have hY : ‖Y‖ < 1 := by
    rw [hYdef, norm_mul, haj, mul_one]
    exact hz
  have hLh : ∀ x ∈ L, Φ'.g x = Φ.g x := hΦΦ
  have hbd : ∀ (x : adjoinFamily L b), (x : Ω) ∈ centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) → ∀ e, ‖expansionCoeff T e x‖ ≤ 1 := fun x hx e =>
    norm_le_one_of_mem_centerSubalgebra (fun y hy => norm_le_one_of_mem_supAdjoinFamily A (norm_le_one_of_isGaussPoint hG hr1) hy) ((extendedTranslation A hr hG hr1).Sg_co x e hx)
  let U : Subalgebra k Ω :=
    { carrier := {x | x ∈ supAdjoinFamily A b ∧ ∃ hx : x ∈ adjoinFamily L b, HasSum (fun e => expansionCoeff T e ⟨x, hx⟩ * Y ^ e) (Φ'.g x)}
      mul_mem' := by
        rintro x y ⟨hx1, hx, hsx⟩ ⟨hy1, hy, hsy⟩
        refine ⟨mul_mem hx1 hy1, mul_mem hx hy, ?_⟩
        have : (⟨x * y, mul_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [this, map_mul]
        exact hasSum_expansionCoeff_mul T hY (hbd _ (le_centerSubalgebra _ hx1)) (hbd _ (le_centerSubalgebra _ hy1)) hsx hsy
      add_mem' := by
        rintro x y ⟨hx1, hx, hsx⟩ ⟨hy1, hy, hsy⟩
        refine ⟨add_mem hx1 hy1, add_mem hx hy, ?_⟩
        have : (⟨x + y, add_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, map_add]
        simp only [expansionCoeff_add, add_mul]
        exact hsx.add hsy
      algebraMap_mem' := fun c => ⟨_root_.algebraMap_mem _ c, _root_.algebraMap_mem (adjoinFamily L b) c, by
        have : (⟨algebraMap k Ω c, _root_.algebraMap_mem (adjoinFamily L b) c⟩ : adjoinFamily L b) = algebraMap k (adjoinFamily L b) c := rfl
        rw [this, AlgEquiv.commutes]
        simp only [expansionCoeff_algebraMap]
        exact hasSum_ite_zero_mul_pow _ _⟩ }
  have hSg : A.Sg ≤ U := fun x hx => by
    have hL := mem_of_mem_axisRing A hx
    refine ⟨(le_sup_left : A.Sg ≤ supAdjoinFamily A b) hx, (le_sup_left : L ≤ adjoinFamily L b) hL, ?_⟩
    have : (⟨x, (le_sup_left : L ≤ adjoinFamily L b) hL⟩ : adjoinFamily L b) = inclusion b ⟨x, hL⟩ := rfl
    rw [this, hLh x hL]
    simp only [hT, expansionCoeff_extendedTaylorAlgHom_inclusion]
    exact hΦ.1 ⟨x, hL⟩ hx
  have hbU : Algebra.adjoin k (Set.range b) ≤ U := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨(le_sup_right : _ ≤ supAdjoinFamily A b) (Algebra.subset_adjoin ⟨i, rfl⟩), apply_mem_adjoinFamily b i, ?_⟩
    have : (⟨b i, apply_mem_adjoinFamily b i⟩ : adjoinFamily L b) = familyElem b i := rfl
    rw [this, hb i]
    simp only [hT, expansionCoeff_extendedTaylorAlgHom_familyElem]
    exact hasSum_ite_zero_mul_pow _ _
  have hYU : supAdjoinFamily A b ≤ U := sup_le hSg hbU
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨g, hg, h, hh, h1, hfe⟩ := hf
    obtain ⟨hg1, hgE, hsg⟩ := hYU hg
    obtain ⟨hh1, hhE, hsh⟩ := hYU hh
    set gE : adjoinFamily L b := ⟨g, hgE⟩
    set hE : adjoinFamily L b := ⟨h, hhE⟩
    have hh0 : h ≠ 0 := by
      rintro rfl
      simp at h1
    have hE0 : hE ≠ 0 := fun h' => hh0 (congrArg Subtype.val h')
    have hfx : f = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hfe, div_eq_mul_inv])
    have hinvb : ∀ e, ‖expansionCoeff T e hE⁻¹‖ ≤ 1 := hbd _ (by simpa [hE] using inv_mem_centerSubalgebra hh h1)
    have hsi := hasSum_expansionCoeff_inv T hY hE0 (hbd _ (le_centerSubalgebra _ hh1)) hinvb hsh
    have hsf := hasSum_expansionCoeff_mul T hY (hbd _ (le_centerSubalgebra _ hg1)) hinvb hsg hsi
    rw [hfx]
    change HasSum (fun e => expansionCoeff T e (gE * hE⁻¹) * (z * a j) ^ e) (Φ'.g ((gE : Ω) * ((hE⁻¹ : adjoinFamily L b) : Ω)))
    rw [map_mul]
    have : ((hE⁻¹ : adjoinFamily L b) : Ω) = (h : Ω)⁻¹ := by simp [hE]
    rw [this, map_inv₀]
    exact hsf
  · obtain ⟨f0, hf0⟩ := hzL
    obtain ⟨hτ, hg⟩ := hΦ.2 f0 hf0
    have hff : f = inclusion b f0 := Subtype.ext (by rw [hf, ← hf0]; rfl)
    refine ⟨?_, ?_⟩
    · rw [hff]
      change extendedTaylorAlgHom A.τ hr hG A.τ0 (inclusion b f0) = _
      rw [extendedTaylorAlgHom_inclusion, hτ, PowerSeries.map_C]
    · rw [hLh z (hf0 ▸ f0.2), hg]

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
