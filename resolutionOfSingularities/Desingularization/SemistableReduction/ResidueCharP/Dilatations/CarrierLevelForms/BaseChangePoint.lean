import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InducedSeries
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.InducedSeries

variable {Ξ K K' : Type u} [CommRing Ξ] [Field K] [Field K']

noncomputable def restrictSeriesHom {ι : Ξ →+* K} (hι : Function.Injective ι) {σ : Type} (τ : K →+* MvPowerSeries σ K) (hk : ∀ f d, ∃ c, ι c = coeff d (τ (ι f))) :
    Ξ →+* MvPowerSeries σ Ξ where
  toFun f := (exists_map_eq_of_coeff_mem_range (hk f)).choose
  map_one' := map_injective hι _ (by rw [(exists_map_eq_of_coeff_mem_range (hk 1)).choose_spec]; simp)
  map_mul' f g := map_injective hι _ (by
    rw [(exists_map_eq_of_coeff_mem_range (hk (f * g))).choose_spec, (map ι).map_mul, (exists_map_eq_of_coeff_mem_range (hk f)).choose_spec, (exists_map_eq_of_coeff_mem_range (hk g)).choose_spec]; simp)
  map_zero' := map_injective hι _ (by rw [(exists_map_eq_of_coeff_mem_range (hk 0)).choose_spec]; simp)
  map_add' f g := map_injective hι _ (by
    rw [(exists_map_eq_of_coeff_mem_range (hk (f + g))).choose_spec, (map ι).map_add, (exists_map_eq_of_coeff_mem_range (hk f)).choose_spec, (exists_map_eq_of_coeff_mem_range (hk g)).choose_spec]; simp)

theorem map_restrictSeriesHom {ι : Ξ →+* K} (hι : Function.Injective ι) {σ : Type} (τ : K →+* MvPowerSeries σ K) (hk : ∀ f d, ∃ c, ι c = coeff d (τ (ι f))) (f : Ξ) :
    map ι (restrictSeriesHom hι τ hk f) = τ (ι f) := (exists_map_eq_of_coeff_mem_range (hk f)).choose_spec

def seriesCompatibleSubring (ι : Ξ →+* K) (r : Ξ →+* K') {σ : Type} (τ : K →+* MvPowerSeries σ K) (τ' : K' →+* MvPowerSeries σ K') : Subring Ξ where
  carrier := {f | ∃ G : MvPowerSeries σ Ξ, map ι G = τ (ι f) ∧ map r G = τ' (r f)}
  mul_mem' := by
    rintro a b ⟨G, h1, h2⟩ ⟨H, h3, h4⟩
    exact ⟨G * H, by simp [h1, h3], by simp [h2, h4]⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨G, h1, h2⟩ ⟨H, h3, h4⟩
    exact ⟨G + H, by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨G, h1, h2⟩
    exact ⟨-G, by simp [h1], by simp [h2]⟩

theorem mem_seriesCompatibleSubring_of_mul_eq_one {ι : Ξ →+* K} {r : Ξ →+* K'} (hι : Function.Injective ι) {σ : Type} {τ : K →+* MvPowerSeries σ K} {τ' : K' →+* MvPowerSeries σ K'}
    (i0 : ∀ f, constantCoeff (τ f) = f) {b e : Ξ} (hb : b ∈ seriesCompatibleSubring ι r τ τ') (hbe : b * e = 1) : e ∈ seriesCompatibleSubring ι r τ τ' := by
  obtain ⟨G, h1, h2⟩ := hb
  have hc : constantCoeff G = b := hι (by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, h1, coeff_zero_eq_constantCoeff_apply, i0])
  let u : Ξˣ := ⟨b, e, hbe, by rw [mul_comm]; exact hbe⟩
  have hm : G * invOfUnit G u = 1 := mul_invOfUnit G u hc
  refine ⟨invOfUnit G u, ?_, ?_⟩
  · have a1 : τ (ι b) * map ι (invOfUnit G u) = 1 := by rw [← h1, ← map_mul, hm, map_one]
    have a2 : τ (ι b) * τ (ι e) = 1 := by rw [← map_mul, ← map_mul, hbe, map_one, map_one]
    calc map ι (invOfUnit G u) = (τ (ι b) * τ (ι e)) * map ι (invOfUnit G u) := by rw [a2, one_mul]
      _ = τ (ι e) * (τ (ι b) * map ι (invOfUnit G u)) := by ring
      _ = τ (ι e) := by rw [a1, mul_one]
  · have a1 : τ' (r b) * map r (invOfUnit G u) = 1 := by rw [← h2, ← map_mul, hm, map_one]
    have a2 : τ' (r b) * τ' (r e) = 1 := by rw [← map_mul, ← map_mul, hbe, map_one, map_one]
    calc map r (invOfUnit G u) = (τ' (r b) * τ' (r e)) * map r (invOfUnit G u) := by rw [a2, one_mul]
      _ = τ' (r e) * (τ' (r b) * map r (invOfUnit G u)) := by ring
      _ = τ' (r e) := by rw [a1, mul_one]

end Desingularization.SemistableReduction.LevelIdeals.InducedSeries

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries

section
variable {Ξ K K' : Type u} [CommRing Ξ] [Field K] [Field K'] {kk : Type u} [Field kk] [Algebra kk K'] {k : Type u} [Field k] {vk : Valuation k ℝ≥0}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {ι : Ξ →+* K} {r : Ξ →+* K'}

theorem IsInducedPresentation.exists_of_expansion_coeff_mem_range (hι : Function.Injective ι) (hr : Function.Surjective r) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)
    (hk : ∀ f d, ∃ c, ι c = coeff d (p.τ (ι f))) (hker : ∀ f, r f = 0 → ∀ d c, ι c = coeff d (p.τ (ι f)) → r c = 0)
    (hT : ∃ t, ι t = p.T) (hkk : ∀ a : kk, ∃ c : Ξ, r c = algebraMap kk K' a ∧ p.τ (ι c) = C (ι c)) :
    ∃ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K', IsInducedPresentation ι r p p' := by
  have hk' : ∀ f d, ∃ c, ι c = coeff d (p.τ.toRingHom (ι f)) := hk
  let ρH := restrictSeriesHom hι p.τ.toRingHom hk'
  have hspec : ∀ f, map ι (ρH f) = p.τ (ι f) := map_restrictSeriesHom hι p.τ.toRingHom hk'
  have hK : ∀ f : Ξ, r f = 0 → map r (ρH f) = 0 := by
    intro f hf
    ext d
    rw [coeff_map, map_zero]
    exact hker f hf d _ (by rw [← coeff_map, hspec])
  let τR : K' →+* MvPowerSeries (Fin p.N) K' := RingHom.liftOfSurjective r hr
    ⟨(map r).comp ρH, fun f hf => RingHom.mem_ker.mpr (hK f (RingHom.mem_ker.mp hf))⟩
  have hτR : ∀ f, τR (r f) = map r (ρH f) := fun f => RingHom.liftOfSurjective_comp_apply r hr _ f
  have hcomm : ∀ a : kk, τR (algebraMap kk K' a) = algebraMap kk (MvPowerSeries (Fin p.N) K') a := by
    intro a
    obtain ⟨c, hc, hfix⟩ := hkk a
    have h2 : ρH c = C c := map_injective hι _ (by rw [hspec, hfix, map_C])
    rw [← hc, hτR, h2, map_C, hc]
    simp [MvPowerSeries.algebraMap_apply]
  obtain ⟨t, ht⟩ := hT
  refine ⟨⟨p.N, AlgHom.mk τR hcomm, ?_, r t, p.ε, ?_⟩, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := hr x
    show constantCoeff (τR (r f)) = r f
    rw [hτR, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    congr 1
    exact hι (by rw [← coeff_map, hspec, coeff_zero_eq_constantCoeff_apply, p.id0])
  · show τR (r t) = C (r t)
    have h2 : ρH t = C t := map_injective hι _ (by rw [hspec, ht, p.expansion_radius, map_C, ht])
    rw [hτR, h2, map_C]
  · rw [isInducedPresentation_mk_iff]
    exact ⟨fun _ => rfl, ⟨t, ht, rfl⟩, fun f => ⟨ρH f, hspec f, (hτR f).symm⟩⟩
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']

theorem inclusion_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) (f : ξ) : L.incl (f : L.FormField) ∈ L.baseChangeSubalgebra ξ :=
  Algebra.subset_adjoin ⟨_, f.2, rfl⟩

theorem baseChangeSubalgebra_le_baseChangePoint (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) : L.baseChangeSubalgebra ξ ≤ L.baseChangePoint ξ :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

noncomputable def toBaseChangePoint (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) : ξ →+* L.baseChangePoint ξ :=
  (subalgebraToField L ξ).codRestrict (L.baseChangePoint ξ).toSubring (fun f => baseChangeSubalgebra_le_baseChangePoint L ξ (inclusion_mem_baseChangeSubalgebra L ξ f))

theorem isInducedPresentation_baseChangePoint {ρ : ξ →+* K'} {ρo : L.baseChangePoint ξ →+* K'} (h : IsResidueMapExtension L ξ ρ ρo) {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'}
    (hind : InducesReducedPresentation ρ p p') : IsInducedPresentation (L.baseChangePoint ξ).val.toRingHom ρo p p' := by
  rw [induces_iff_induces_comp_inclusion] at hind
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  dsimp only at hN
  subst hN
  rw [isInducedPresentation_mk_iff] at hind ⊢
  obtain ⟨hε, ⟨t, ht, hT'⟩, hI⟩ := hind
  have hval : Function.Injective (L.baseChangePoint ξ).val.toRingHom := Subtype.val_injective
  have hj1 : (L.baseChangePoint ξ).val.toRingHom.comp (toBaseChangePoint L ξ) = subalgebraToField L ξ := rfl
  have hj2 : ρo.comp (toBaseChangePoint L ξ) = ρ := RingHom.ext fun f => h.ext f _
  refine ⟨hε, ⟨toBaseChangePoint L ξ t, ht, by rw [hT']; exact (h.ext t _).symm⟩, ?_⟩
  let 𝒢 := seriesCompatibleSubring (L.baseChangePoint ξ).val.toRingHom ρo p.τ.toRingHom τ'.toRingHom
  have hgen : ∀ f : ξ, toBaseChangePoint L ξ f ∈ 𝒢 := by
    intro f
    obtain ⟨G, a, b⟩ := hI f
    refine ⟨map (toBaseChangePoint L ξ) G, ?_, ?_⟩
    · rw [← RingHom.comp_apply, ← map_comp, hj1]; exact a
    · rw [← RingHom.comp_apply, ← map_comp, hj2]
      have : ρo (toBaseChangePoint L ξ f) = ρ f := h.ext f _
      rw [this]; exact b
  have hconst : ∀ c : g.vE.integer, algebraMap g.vE.integer (L.baseChangePoint ξ) c ∈ 𝒢 := by
    intro c
    refine ⟨C (algebraMap g.vE.integer (L.baseChangePoint ξ) c), ?_, ?_⟩
    · rw [map_C]
      have e1 : (L.baseChangePoint ξ).val.toRingHom (algebraMap g.vE.integer (L.baseChangePoint ξ) c) = algebraMap g.Eb K (c : g.Eb) := rfl
      rw [e1]
      show _ = p.τ (algebraMap g.Eb K (c : g.Eb))
      rw [p.τ.commutes]
      simp [MvPowerSeries.algebraMap_apply]
    · rw [map_C, h.const]
      show _ = τ' (algebraMap kk K' (g.ρ c))
      rw [τ'.commutes]
      simp [MvPowerSeries.algebraMap_apply]
  have hA : ∀ x (hx : x ∈ L.baseChangeSubalgebra ξ), (⟨x, baseChangeSubalgebra_le_baseChangePoint L ξ hx⟩ : L.baseChangePoint ξ) ∈ 𝒢 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact hgen ⟨f, hf⟩
    | algebraMap c => exact hconst c
    | add x y hx hy h1 h2 => exact 𝒢.add_mem h1 h2
    | mul x y hx hy h1 h2 => exact 𝒢.mul_mem h1 h2
  have hall : ∀ x (hx : x ∈ L.baseChangePoint ξ), (⟨x, hx⟩ : L.baseChangePoint ξ) ∈ 𝒢 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact hA x hx
      · have hb0 : (b : K) ≠ 0 := by
          intro h0
          exact hb (by rw [(Subtype.ext h0 : b = 0)]; exact (L.extendedMaxIdeal ξ).zero_mem)
        refine mem_seriesCompatibleSubring_of_mul_eq_one hval p.id0 (hA b b.2) (Subtype.ext ?_)
        show (b : K) * (b : K)⁻¹ = 1
        exact mul_inv_cancel₀ hb0
    | algebraMap c => exact hconst c
    | add x y hx hy h1 h2 => exact 𝒢.add_mem h1 h2
    | mul x y hx hy h1 h2 => exact 𝒢.mul_mem h1 h2
  exact fun f => hall f f.2

end Desingularization.SemistableReduction.LevelIdeals
