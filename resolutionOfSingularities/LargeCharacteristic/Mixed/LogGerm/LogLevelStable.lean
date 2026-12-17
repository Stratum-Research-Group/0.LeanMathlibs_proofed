import LargeCharacteristic.Mixed.LogGerm.CompareLevels

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section LogLevelStable

theorem logLevelStable_map_mem {R R' : Type*} [CommRing R] [CommRing R'] (φ : R ≃+* R') {k : ℕ}
    (z : Fin k → R) (ω : Fin k → ℝ) (c : ℝ) {g : R} (hg : g ∈ valuativeLevel z ω c) :
    φ g ∈ valuativeLevel (fun i => φ (z i)) ω c := by
  intro v hv h0 r hr hz
  have hsupp : (v.comap (φ : R →+* R')).supp = v.supp.comap (φ : R →+* R') := by
    ext t
    rw [AddValuation.mem_supp_iff, Ideal.mem_comap, AddValuation.mem_supp_iff]
    rfl
  have hmin : (v.comap (φ : R →+* R')).supp ∈ minimalPrimes R := by
    rw [hsupp]
    have hv' : v.supp ∈ (⊥ : Ideal R').minimalPrimes := hv
    have h1 := Ideal.minimalPrimes_comap_of_surjective (f := (φ : R →+* R')) φ.surjective hv'
    have h2 : Ideal.comap (φ : R →+* R') (⊥ : Ideal R') = ⊥ :=
      Ideal.comap_bot_of_injective _ φ.injective
    rw [h2] at h1
    exact h1
  exact hg (v.comap (φ : R →+* R')) hmin (fun h => h0 (φ h)) r hr fun i => hz i

theorem logLevelStable_le_of_mul {R : Type*} [CommRing R] {k : ℕ} {z z' : Fin k → R}
    (h : ∀ i, ∃ c : R, z' i = c * z i) (ω : Fin k → ℝ) (a : ℝ) :
    valuativeLevel z' ω a ≤ valuativeLevel z ω a := by
  intro g hg v hv h0 r hr hz
  refine hg v hv h0 r hr fun i => ?_
  obtain ⟨c, hc⟩ := h i
  rw [hc, v.map_mul]
  calc ((ω i * r : ℝ) : WithTop ℝ) = 0 + ((ω i * r : ℝ) : WithTop ℝ) := (zero_add _).symm
    _ ≤ v c + v (z i) := add_le_add (h0 c) (hz i)

private theorem logLevelStable_radical_mem {D : Type*} [CommRing D] {s : ℕ} (e : Fin s → D)
    (φ : D →+* D) (h : ∀ j, φ (e j) ∈ Ideal.span (Set.range e)) {t : D}
    (ht : t ∈ (Ideal.span (Set.range e)).radical) : φ t ∈ (Ideal.span (Set.range e)).radical := by
  obtain ⟨n, hn⟩ := ht
  refine ⟨n, ?_⟩
  rw [← map_pow]
  have hle : Ideal.map φ (Ideal.span (Set.range e)) ≤ Ideal.span (Set.range e) := by
    rw [Ideal.map_span]
    apply Ideal.span_le.2
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact h j
  exact hle (Ideal.mem_map_of_mem φ hn)

theorem logLevelStable_stratumEquiv {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    (e : Fin s → D) (σ : D ≃+* D) (c : Fin s → D) (hc : ∀ j, IsUnit (c j))
    (hσ : ∀ j, σ (e j) = c j * e j) :
    ∃ τ : logStratum D e ≃+* logStratum D e,
      ∀ t, τ (logStratumMk D e t) = logStratumMk D e (σ t) := by
  have h1 : ∀ j, (σ : D →+* D) (e j) ∈ Ideal.span (Set.range e) := fun j => by
    change σ (e j) ∈ _
    rw [hσ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have h2 : ∀ j, (σ.symm : D →+* D) (e j) ∈ Ideal.span (Set.range e) := fun j => by
    change σ.symm (e j) ∈ _
    obtain ⟨b, hb⟩ := ((hc j).map σ.symm).exists_left_inv
    have heq : σ.symm (e j) = b * e j := by
      calc σ.symm (e j) = b * σ.symm (c j) * σ.symm (e j) := by rw [hb, one_mul]
        _ = b * e j := by rw [mul_assoc, ← map_mul, ← hσ, RingEquiv.symm_apply_apply]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨Ideal.quotientEquiv _ _ σ ?_, fun t => Ideal.quotientEquiv_mk _ _ _ _ t⟩
  apply le_antisymm
  · intro t ht
    have := Ideal.mem_map_of_mem (σ : D →+* D) (logLevelStable_radical_mem e _ h2 ht)
    simpa using this
  · exact Ideal.map_le_iff_le_comap.2 fun t ht => logLevelStable_radical_mem e _ h1 ht

theorem logLevelStable_isLift {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} (σ : D ≃+* D) (c : Fin s → D) (hc : ∀ j, IsUnit (c j))
    (hσ : ∀ j, σ (e j) = c j * e j) (hL : IsLogGermLift (e := e) g x Y u w) :
    IsLogGermLift (e := e) g (fun i => σ (x i)) (fun j => σ (Y j)) (fun k => σ (u k)) w := by
  obtain ⟨hspan, hdim, hw, hpsi, hstr⟩ := hL
  have hmaxφ : ∀ (φ : D ≃+* D) (t : D), t ∈ maximalIdeal D → φ t ∈ maximalIdeal D := by
    intro φ t ht
    rw [mem_maximalIdeal, mem_nonunits_iff] at ht ⊢
    intro hu
    exact ht (by simpa using hu.map φ.symm)
  have hmem : ∀ t, t ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e →
      t ∈ maximalIdeal D := fun t ht => hspan ▸ Ideal.subset_span ht
  refine ⟨?_, hdim, hw, hpsi, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro t (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · exact hmaxφ σ _ (hmem _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      · exact hmaxφ σ _ (hmem _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      · exact hmaxφ σ _ (hmem _ (Or.inl (Or.inr ⟨k, rfl⟩)))
      · exact hmem _ (Or.inr ⟨j, rfl⟩)
    · intro t ht
      have ht' : σ.symm t ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) :=
        hspan.symm ▸ hmaxφ σ.symm t ht
      have hle : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) ≤
          (Ideal.span (Set.range (fun i => σ (x i)) ∪ Set.range (fun j => σ (Y j)) ∪
            Set.range (fun k => σ (u k)) ∪ Set.range e)).comap (σ : D →+* D) := by
        rw [Ideal.span_le]
        rintro t (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
        · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
        · exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
        · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          have hej : (σ : D →+* D) (e j) = c j * e j := hσ j
          rw [hej]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
      have := hle ht'
      rw [Ideal.mem_comap] at this
      simpa using this
  · obtain ⟨τ, hτ⟩ := logLevelStable_stratumEquiv e σ c hc hσ
    intro i
    have h := logLevelStable_map_mem τ _ _ _ (hstr i)
    simp only [hτ] at h
    exact h

theorem logLevelStable_mem {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w) (σ : D ≃+* D) (c : Fin s → D)
    (hc : ∀ j, IsUnit (c j)) (hσ : ∀ j, σ (e j) = c j * e j) (r : ℝ) {z : D}
    (hz : z ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r) :
    σ z ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r := by
  have hmul : ∀ i, ∃ c' : D,
      σ (Fin.append Y e i) = c' * Fin.append (fun j => σ (Y j)) e i := by
    intro i
    refine Fin.addCases (fun j => ⟨1, ?_⟩) (fun j => ⟨c j, ?_⟩) i
    · simp
    · simp [hσ]
  have hmove : ∀ {t : D} {b : ℝ},
      t ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) b →
        σ t ∈ valuativeLevel (Fin.append (fun j => σ (Y j)) e)
          (Fin.append (fun j => (w j : ℝ)) ε) b :=
    fun ht => logLevelStable_le_of_mul hmul _ _ (logLevelStable_map_mem σ _ _ _ ht)
  have hε' : ε ∈ logOmega (e := e) (fun i => σ (x i)) (fun j => σ (Y j)) w :=
    ⟨hε.1, fun i => hmove (hε.2 i)⟩
  have hL' := logLevelStable_isLift g σ c hc hσ hL
  rw [logCompare_levels g hD hL hNg hg hL' hε hε' r]
  exact hmove hz

end LogLevelStable

end LargeCharacteristic.Mixed

end
