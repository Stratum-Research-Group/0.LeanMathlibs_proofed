import LargeCharacteristic.Mixed.LogGerm.BaseChangeFlat
import LargeCharacteristic.Mixed.LogGerm.BaseChangeSteps
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Core

variable {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [IsLocalRing D₁] [IsLocalRing D₂]
  {p₀ N₀ : ℕ} [NeZero N₀] {s : ℕ}

private theorem logBaseChange_filtration_map (θ : D₁ →+* D₂) (E : Fin s → D₁) {m a : ℕ}
    (x : Fin m → D₁) (Y : Fin a → D₁) (w : Fin a → ℚ) (ε : Fin s → ℝ) (r : ℝ) :
    logFiltration (e := fun j => θ (E j)) (fun i => θ (x i)) (fun j => θ (Y j)) w ε r =
      (logFiltration (e := E) x Y w ε r).map θ := by
  unfold logFiltration
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨α, β, γ, hr, rfl⟩
    exact ⟨_, ⟨α, β, γ, hr, rfl⟩, by simp [map_prod, map_pow, map_mul]⟩
  · rintro ⟨_, ⟨α, β, γ, hr, rfl⟩, rfl⟩
    exact ⟨α, β, γ, hr, by simp [map_prod, map_pow, map_mul]⟩

private theorem logBaseChange_append_map (θ : D₁ →+* D₂) {a : ℕ} (Y : Fin a → D₁)
    (E : Fin s → D₁) :
    Fin.append (fun j => θ (Y j)) (fun j => θ (E j)) = fun i => θ (Fin.append Y E i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private theorem logBaseChange_omega_eq {θ : D₁ →+* D₂} [IsLocalHom θ]
    (hθf : θ.Flat) {Ng : ℕ} (g : Gauge Ng) (E : Fin s → D₁) (hD₁ : IsLogGerm D₁ E p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => θ (E j)) p₀ N₀) {m a f : ℕ} {x : Fin m → D₁}
    {Y : Fin a → D₁} {u : Fin f → D₁} {w : Fin a → ℚ} (hL : IsLogGermLift (e := E) g x Y u w) :
    logOmega (e := fun j => θ (E j)) (fun i => θ (x i)) (fun j => θ (Y j)) w =
      logOmega (e := E) x Y w := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have := hD₁.isReduced
  have := hD₂.isReduced
  have hz : ∀ i, Fin.append Y E i ∈ maximalIdeal D₁ := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, ← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hD₁.mem_maximalIdeal j
  ext ε
  simp only [logOmega]
  refine and_congr_right fun hε => forall_congr' fun i => ?_
  rw [logBaseChange_append_map]
  have hω : ∀ k, 0 ≤ Fin.append (fun j => (w j : ℝ)) ε k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact_mod_cast (hL.2.2.1 j).1.le
    · rw [Fin.append_right]; exact hε j
  exact logBaseChangeSteps_level θ hθf _ hz _ hω 1 (x i)

private theorem logBaseChange_core (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    {θ : D₁ →+* D₂} [IsLocalHom θ] (hθf : θ.Flat) (E : Fin s → D₁)
    (hD₁ : IsLogGerm D₁ E p₀ N₀) (hD₂ : IsLogGerm D₂ (fun j => θ (E j)) p₀ N₀)
    (hlift : ∀ (m a f : ℕ) (x : Fin m → D₁) (Y : Fin a → D₁) (u : Fin f → D₁) (w : Fin a → ℚ),
      IsLogGermLift (e := E) g x Y u w → ∃ (f' : ℕ) (u' : Fin f' → D₂),
        IsLogGermLift (e := fun j => θ (E j)) g (fun i => θ (x i)) (fun j => θ (Y j)) u' w)
    (hmu : logMu D₂ (fun j => θ (E j)) = logMu D₁ E)
    (hsol : ∀ (m a f : ℕ) (x : Fin m → D₁) (Y : Fin a → D₁) (u : Fin f → D₁) (w : Fin a → ℚ),
      IsLogGermLift (e := E) g x Y u w → ∀ ε : Fin s → ℝ, ε ∈ logOmega (e := E) x Y w →
        (∀ j, 0 < ε j) →
        IsLogSolvableAt (e := fun j => θ (E j)) g (fun i => θ (x i)) (fun j => θ (Y j)) w ε →
        IsLogSolvableAt (e := E) g x Y w ε) :
    logMu D₂ (fun j => θ (E j)) = logMu D₁ E ∧
      logVal D₂ (fun j => θ (E j)) g g = logVal D₁ E g g ∧
      logEpStar D₂ (fun j => θ (E j)) g g = logEpStar D₁ E g g ∧
      logOmegaStar D₂ (fun j => θ (E j)) g = logOmegaStar D₁ E g ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → logDIdeal D₂ (fun j => θ (E j)) g g r =
        (logDIdeal D₁ E g g r).map θ) ∧
      logPStar D₂ (fun j => θ (E j)) g g = (logPStar D₁ E g g).map θ := by
  have hg₁ : g.Good (ringChar (ResidueField D₁)) := hg _ hD₁.le_residueChar
  have hg₂ : g.Good (ringChar (ResidueField D₂)) := hg _ hD₂.le_residueChar
  have hS1 : ∀ (m a f : ℕ) (x : Fin m → D₁) (Y : Fin a → D₁) (u : Fin f → D₁)
      (w : Fin a → ℚ), IsLogGermLift (e := E) g x Y u w → ∃ (f' : ℕ) (u' : Fin f' → D₂),
        IsLogGermLift (e := fun j => θ (E j)) g (fun i => θ (x i)) (fun j => θ (Y j)) u' w ∧
        logOmega (e := fun j => θ (E j)) (fun i => θ (x i)) (fun j => θ (Y j)) w =
          logOmega (e := E) x Y w := by
    intro m a f x Y u w hL
    obtain ⟨f', u', hL'⟩ := hlift m a f x Y u w hL
    exact ⟨f', u', hL', logBaseChange_omega_eq hθf g E hD₁ hD₂ hL⟩
  have hS3 : logOmegaStar D₂ (fun j => θ (E j)) g ⊆ logOmegaStar D₁ E g := by
    obtain ⟨m, a, f, x, Y, u, w, hL, hopt⟩ := logOptimal_exists g hg₁ hD₁
    obtain ⟨f', u', hL', hΩ⟩ := hS1 m a f x Y u w hL
    have hτ : ∀ ε, logTau D₂ (fun j => θ (E j)) (fun i => θ (x i)) (fun j => θ (Y j)) w ε =
        logTau D₁ E x Y w ε := by
      intro ε
      unfold logTau
      rw [hΩ]
    have hopt' := logOptimal_of_not_solvable g hD₂ hL' rfl hg₂ (by
      intro ε hε h1 hs
      have hεR : ∀ j, 0 < (ε j : ℝ) := fun j => by exact_mod_cast hε j
      have hmem : (fun j => (ε j : ℝ)) ∈ logOmega (e := E) x Y w := by
        rw [logTau_one_le_iff (g := g) hD₁ hL hεR, ← hτ, h1]
      exact logOptimal_not_solvable g hD₁ hL rfl hg₁ hopt ε hε (by rw [← hτ]; exact h1)
        (hsol m a f x Y u w hL _ hmem hεR hs))
    rintro ε ⟨m', a', f'', x', Y', u'', w', hL'', hε⟩
    exact ⟨m, a, f, x, Y, u, w, hL, by rw [← hΩ]; exact hopt' m' a' f'' x' Y' u'' w' hL'' hε⟩
  have hinv1 : logInv1 D₂ (fun j => θ (E j)) g = logInv1 D₁ E g := by
    obtain ⟨-, m, a, f, x, Y, u, w, hL⟩ := logGerm_exists_lift g hg₁ hD₁
    obtain ⟨f', u', hL', -⟩ := hS1 m a f x Y u w hL
    rw [← hL.2.2.2.1, ← hL'.2.2.2.1]
  have hΩ : logOmegaStar D₂ (fun j => θ (E j)) g = logOmegaStar D₁ E g := by
    refine le_antisymm hS3 ?_
    rintro ε ⟨m, a, f, x, Y, u, w, hL, hε⟩
    obtain ⟨f', u', hL', hΩL⟩ := hS1 m a f x Y u w hL
    exact ⟨m, a, f', _, _, u', w, hL', by rw [hΩL]; exact hε⟩
  have hinv2 : logInv2 D₂ (fun j => θ (E j)) g g = logInv2 D₁ E g g := by
    unfold logInv2
    rw [hΩ]
  obtain ⟨hm₁, hψ₁, -⟩ := logEpStar_spec g hg₁ hD₁
  obtain ⟨-, -, huniq₂⟩ := logEpStar_spec g hg₂ hD₂
  have hεR : (fun j => (logEpStar D₁ E g g j : ℝ)) =
      fun j => (logEpStar D₂ (fun j => θ (E j)) g g j : ℝ) :=
    huniq₂ _ (by rw [hΩ]; exact hm₁) (by rw [hinv2]; exact hψ₁)
  have hε : logEpStar D₂ (fun j => θ (E j)) g g = logEpStar D₁ E g g := by
    funext j
    exact_mod_cast (congrFun hεR j).symm
  obtain ⟨m, a, f, x, Y, u, w, hL, hεL⟩ := hm₁
  obtain ⟨f', u', hL', hΩL⟩ := hS1 m a f x Y u w hL
  have hεL' : (fun j => (logEpStar D₂ (fun j => θ (E j)) g g j : ℝ)) ∈
      logOmega (e := fun j => θ (E j)) (fun i => θ (x i)) (fun j => θ (Y j)) w := by
    rw [hΩL, hε]; exact hεL
  obtain ⟨hd₁, hP₁⟩ := logDIdeal_eq g hg₁ hD₁ hL hεL
  obtain ⟨hd₂, hP₂⟩ := logDIdeal_eq g hg₂ hD₂ hL' hεL'
  refine ⟨hmu, ?_, hε, hΩ, fun r hr0 hr1 => ?_, ?_⟩
  · unfold logVal
    rw [hinv1, hinv2]
  · rw [hd₂ r hr0 hr1, hd₁ r hr0 hr1, hε, logBaseChange_filtration_map]
  · rw [hP₂, hP₁, Ideal.map_span, hε]
    congr 1
    simp only [Set.image_union, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨E j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, rfl⟩

end Core

private theorem logBaseChange_isLocalHom {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂]
    [CommRing D₁] [CommRing D₂] [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁]
    [IsLocalRing D₂] [IsNoetherianRing D₁] (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ι₂ : O₂ →+* D₂}
    (hι₂ : LocalInvariant.IsLocalCompletion ι₂) {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) :
    IsLocalHom θ := by
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hle : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁, Ideal.map_map, hθ,
      Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.comp_apply, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal r).mp hr (isUnit_of_map_unit ρ r (isUnit_of_map_unit ι₂ _ hu))
  refine ⟨fun a ha => ?_⟩
  by_contra h
  exact (mem_maximalIdeal _).mp (hle (Ideal.mem_map_of_mem θ ((mem_maximalIdeal a).mpr h))) ha

section BaseChange

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂] {p₀ N₀ : ℕ} [NeZero N₀]
  {s : ℕ}

theorem logBaseChange_fs (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀) :
    logMu D₂ (fun j => ι₂ (ρ (e j))) = logMu D₁ (fun j => ι₁ (e j)) ∧
      logVal D₂ (fun j => ι₂ (ρ (e j))) g g = logVal D₁ (fun j => ι₁ (e j)) g g ∧
      logEpStar D₂ (fun j => ι₂ (ρ (e j))) g g = logEpStar D₁ (fun j => ι₁ (e j)) g g ∧
      logOmegaStar D₂ (fun j => ι₂ (ρ (e j))) g = logOmegaStar D₁ (fun j => ι₁ (e j)) g ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → logDIdeal D₂ (fun j => ι₂ (ρ (e j))) g g r =
        (logDIdeal D₁ (fun j => ι₁ (e j)) g g r).map θ) ∧
      logPStar D₂ (fun j => ι₂ (ρ (e j))) g g = (logPStar D₁ (fun j => ι₁ (e j)) g g).map θ  := by
  have hθι : ∀ r, θ (ι₁ r) = ι₂ (ρ r) := fun r => congrArg (fun h : O₁ →+* D₂ => h r) hθ
  have hE : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) := funext fun j => (hθι (e j)).symm
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have hθf : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have : IsLocalHom θ := logBaseChange_isLocalHom ρ hι₁ hι₂ hθ
  have hD₂' := hD₂
  rw [hE] at hD₂'
  have key := logBaseChange_core g hg hθf (fun j => ι₁ (e j)) hD₁ hD₂'
    (fun m a f x Y u w hL => by
      have h := logBaseChangeSteps_lift_fs g hg ρ hι₁ hι₂ hflat hθ hS b hb d hd e hD₁ hD₂ hL
      rwa [hE] at h)
    (by
      have h := logBaseChangeSteps_mu_fs g hg ρ hι₁ hι₂ hflat hθ hS b hb d hd e hD₁ hD₂
      rwa [hE] at h)
    (fun m a f x Y u w hL ε hε hεpos hs => logBaseChangeSteps_solvable_fs g hg ρ hι₁ hι₂ hflat hθ
      hS b hb d hd e hD₁ hD₂ hL hε hεpos (by rwa [hE]))
  rw [hE]
  exact key

theorem logBaseChange_sep (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀) :
    logMu D₂ (fun j => ι₂ (ρ (e j))) = logMu D₁ (fun j => ι₁ (e j)) ∧
      logVal D₂ (fun j => ι₂ (ρ (e j))) g g = logVal D₁ (fun j => ι₁ (e j)) g g ∧
      logEpStar D₂ (fun j => ι₂ (ρ (e j))) g g = logEpStar D₁ (fun j => ι₁ (e j)) g g ∧
      logOmegaStar D₂ (fun j => ι₂ (ρ (e j))) g = logOmegaStar D₁ (fun j => ι₁ (e j)) g ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → logDIdeal D₂ (fun j => ι₂ (ρ (e j))) g g r =
        (logDIdeal D₁ (fun j => ι₁ (e j)) g g r).map θ) ∧
      logPStar D₂ (fun j => ι₂ (ρ (e j))) g g = (logPStar D₁ (fun j => ι₁ (e j)) g g).map θ  := by
  have hθι : ∀ r, θ (ι₁ r) = ι₂ (ρ r) := fun r => congrArg (fun h : O₁ →+* D₂ => h r) hθ
  have hE : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) := funext fun j => (hθι (e j)).symm
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have hθf : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have : IsLocalHom θ := logBaseChange_isLocalHom ρ hι₁ hι₂ hθ
  have hD₂' := hD₂
  rw [hE] at hD₂'
  have key := logBaseChange_core g hg hθf (fun j => ι₁ (e j)) hD₁ hD₂'
    (fun m a f x Y u w hL => by
      have h := logBaseChangeSteps_lift_sep g hg ρ hι₁ hι₂ hflat hθ hS hj e hD₁ hD₂ hL
      rwa [hE] at h)
    (by
      have h := logBaseChangeSteps_mu_sep g hg ρ hι₁ hι₂ hflat hθ hS hj e hD₁ hD₂
      rwa [hE] at h)
    (fun m a f x Y u w hL ε hε hεpos hs => logBaseChangeSteps_solvable_sep g hg ρ hι₁ hι₂ hflat hθ
      hS hj e hD₁ hD₂ hL hε hεpos (by rwa [hE]))
  rw [hE]
  exact key

end BaseChange

end LargeCharacteristic.Mixed

end

