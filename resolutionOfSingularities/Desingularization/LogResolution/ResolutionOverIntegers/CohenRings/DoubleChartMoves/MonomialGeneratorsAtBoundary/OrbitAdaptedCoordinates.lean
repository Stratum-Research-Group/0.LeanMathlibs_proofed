import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedLogLiftExistence
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def IsStableUnderHomogeneousAway {l : ℕ} (G : TorusGrading Λ K l) (x : Subalgebra Λ K)
    (P : ∀ (n : ℕ) (A : Subalgebra Λ K), (Fin n → A) → Finset (Fin n) → (Fin n → Fin l → ℤ) → Prop) : Prop :=
  ∀ n (A : Subalgebra Λ K) (xA : Fin n → A) xs wt (f : A) d, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → G.IsHomogeneous A → (f : K) ∈ G.pc d → IsUnitIn x (f : K) →
    P n A xA xs wt → P n (adjoinInv A f) (fun i => toAdjoinInv A f (xA i)) xs wt

def IsOrbitAdaptedCoordinates {j : ℕ} (G : TorusGrading Λ K (j + 1)) (x R : Subalgebra Λ K) (n : ℕ) (A : Subalgebra Λ K) (xA : Fin n → A)
    (xs : Finset (Fin n)) (wt : Fin n → Fin (j + 1) → ℤ) : Prop :=
  (R ∈ spec A ∧ ∀ i ∈ xs, ((xA i : A) : K) ∈ nonUnitsIn R) ∧
  x ∈ spec A ∧ (∀ i, ((xA i : A) : K) ∈ G.pc (wt i)) ∧
  ∃ (iν : Fin n) (Io : Finset (Fin n)),
    iν ∉ Io ∧ xs ⊆ Io ∧ (∀ i ∈ Io, ((xA i : A) : K) ∈ nonUnitsIn x) ∧
    ∃ ν : Aˣ, (ν : A) = xA iν ∧ 1 ≤ wt iν (Fin.last j) ∧
    (∀ i, i ∉ Io → i ≠ iν → wt i (Fin.last j) = 0) ∧
    (∀ (l : Fin (j + 1) → ℤ) (a : A), (a : K) ∈ G.pc l → ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : A),
      l₀ (Fin.last j) = 0 ∧ (c₀ : K) ∈ G.pc l₀ ∧
      a - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span ((fun i => xA i) '' (Io : Set (Fin n)))) ∧
    ∀ (l : Fin (j + 1) → ℤ) (a : A), l (Fin.last j) = 0 → (a : K) ∈ G.pc l →
      a ∉ Ideal.span ((fun i => xA i) '' (Io : Set (Fin n))) →
      ∃ b : A, a * b - 1 ∈ Ideal.span ((fun i => xA i) '' (Io : Set (Fin n)))

theorem pow_mem_smul {l : ℕ} (G : TorusGrading Λ K l) {y : K} {w : Fin l → ℤ} (h : y ∈ G.pc w) (n : ℕ) : y ^ n ∈ G.pc ((n : ℤ) • w) := by
  induction n with
  | zero => simpa using G.one
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_smul, one_smul]; exact G.mul _ _ _ _ ih h

theorem zpow_mem_smul {l : ℕ} (G : TorusGrading Λ K l) {y : K} {w : Fin l → ℤ} (h : y ∈ G.pc w) (k : ℤ) : y ^ k ∈ G.pc (k • w) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem_smul G h n
  · rw [zpow_neg, zpow_natCast, neg_smul]; exact G.inv _ _ (pow_mem_smul G h n)

theorem coe_units_zpow {A : Subalgebra Λ K} (ν : Aˣ) (k : ℤ) : (((ν ^ k : Aˣ) : A) : K) = ((ν : A) : K) ^ k := by
  have h := map_zpow (Units.map (A.val.toRingHom : A →* K)) ν k
  calc (((ν ^ k : Aˣ) : A) : K) = ((Units.map (A.val.toRingHom : A →* K) (ν ^ k) : Kˣ) : K) := rfl
    _ = (((Units.map (A.val.toRingHom : A →* K) ν) ^ k : Kˣ) : K) := by rw [h]
    _ = ((ν : A) : K) ^ k := by rw [Units.val_zpow_eq_zpow_val]; rfl

theorem mem_span_of_sub_mem_span_of_ne {l : ℕ} (G : TorusGrading Λ K l) {A : Subalgebra Λ K} (hA : G.IsHomogeneous A) {S : Set A}
    (hS : ∀ s ∈ S, ∃ w, (s : K) ∈ G.pc w) {a b : A} {w w' : Fin l → ℤ} (ha : (a : K) ∈ G.pc w) (hb : (b : K) ∈ G.pc w')
    (hw : w ≠ w') (h : a - b ∈ Ideal.span S) : a ∈ Ideal.span S := by
  classical
  let 𝒜 : (Fin l → ℤ) → AddSubgroup A := fun l => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece G A l).toAddSubgroup
  let _ : GradedRing 𝒜 := ChartDomainShrinking.subalgebraGradedRing G A hA
  have hI := Ideal.homogeneous_span 𝒜 S (fun s hs => (hS s hs).imp fun _ h => h)
  have h1 := hI w h
  have e1 : (DirectSum.decompose 𝒜 a w : A) = a := DirectSum.decompose_of_mem_same 𝒜 (show a ∈ 𝒜 w from ha)
  have e2 : (DirectSum.decompose 𝒜 b w : A) = 0 := DirectSum.decompose_of_mem_ne 𝒜 (show b ∈ 𝒜 w' from hb) hw.symm
  rwa [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, e1, e2, sub_zero] at h1

theorem isStableUnderHomogeneousAway_of_le {j : ℕ} (G : TorusGrading Λ K (j + 1)) {x R : Subalgebra Λ K} (hxR : x ≤ R) : IsStableUnderHomogeneousAway G x (IsOrbitAdaptedCoordinates G x R) := by
  classical
  rintro n A xA xs wt f d hA hI hf hu ⟨⟨hR, hxsR⟩, hx, hwt, iν, Io, h1, h2, h3, ν, hν, h4, h5, h6, h7⟩
  have h0 : (f : K) ≠ 0 := hu.2.1
  set mm := Ideal.span ((fun i => xA i) '' (Io : Set (Fin n))) with hmm
  have hS : ∀ s ∈ (fun i => xA i) '' (Io : Set (Fin n)), ∃ w, (s : K) ∈ G.pc w := by
    rintro _ ⟨i, -, rfl⟩; exact ⟨_, hwt i⟩
  have hνK : ∀ k : ℤ, (((ν ^ k : Aˣ) : A) : K) ∈ G.pc (k • wt iν) := fun k => by
    rw [coe_units_zpow, hν]; exact zpow_mem_smul G (hwt iν) k
  have key : ∀ (l : Fin (j + 1) → ℤ) (a : A), (a : K) ∈ G.pc l → a ∉ mm →
      ∃ k : ℤ, l (Fin.last j) = k * wt iν (Fin.last j) := fun l a ha hn => by
    obtain ⟨k, l₀, c₀, e0, hc, hm⟩ := h6 l a ha
    by_cases hl : l = l₀ + k • wt iν
    · exact ⟨k, by rw [hl]; simp [e0]⟩
    · exact absurd (mem_span_of_sub_mem_span_of_ne G hI hS ha (b := c₀ * ((ν ^ k : Aˣ) : A)) (G.mul _ _ _ _ hc (hνK k)) hl hm) hn
  have hfm : f ∉ mm := by
    obtain ⟨q, hq, rfl⟩ := hx
    have hle : mm ≤ q := Ideal.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact not_not.1 fun hn => (h3 i hi).2 ((isUnitIn_localizationAt_iff hq _).2 hn))
    exact fun h => (isUnitIn_localizationAt_iff hq f).1 hu (hle h)
  obtain ⟨kf, hkf⟩ := key d f hf hfm
  have hmap : ∀ a ∈ mm, toAdjoinInv A f a ∈ Ideal.span ((fun i => toAdjoinInv A (f : K) (xA i)) '' (Io : Set (Fin n))) := fun a ha => by
    have := Ideal.mem_map_of_mem (toAdjoinInv A (f : K)) ha
    rwa [hmm, Ideal.map_span, Set.image_image] at this
  have hnum : ∀ (l : Fin (j + 1) → ℤ) (a' : adjoinInv A (f : K)), (a' : K) ∈ G.pc l →
      a' ∉ Ideal.span ((fun i => toAdjoinInv A (f : K) (xA i)) '' (Io : Set (Fin n))) →
      ∃ (m : ℕ) (a : A), (a : K) = (f : K) ^ m * a' ∧ (a : K) ∈ G.pc ((m : ℤ) • d + l) ∧ a ∉ mm := fun l a' ha hn => by
    obtain ⟨m, hm⟩ := (mem_adjoinInv_iff f.2 h0).1 a'.2
    refine ⟨m, ⟨_, hm⟩, rfl, G.mul _ _ _ _ (pow_mem_smul G hf m) ha, fun h => hn ?_⟩
    have e : a' = (⟨(f : K)⁻¹, inv_mem_adjoinInv A f⟩ : adjoinInv A (f : K)) ^ m * toAdjoinInv A f ⟨_, hm⟩ := Subtype.ext (by
      show (a' : K) = ((f : K)⁻¹) ^ m * ((f : K) ^ m * a')
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul])
    rw [e]; exact Ideal.mul_mem_left _ _ (hmap _ h)
  have hsp : ∀ y ∈ spec A, IsUnitIn y (f : K) → y ∈ spec (adjoinInv A (f : K)) := fun y hy hu' => by
    rw [(isNormalAffineChart_adjoinInv_and_spec_eq hA f.2 h0).2]; exact ⟨hy, hu'⟩
  let ν' : (adjoinInv A (f : K))ˣ := Units.map (toAdjoinInv A (f : K) : A →* adjoinInv A (f : K)) ν
  have hν' : ∀ k : ℤ, (((ν' ^ k : (adjoinInv A (f : K))ˣ) : adjoinInv A (f : K)) : K) ∈ G.pc (k • wt iν) := fun k => by
    rw [coe_units_zpow, show ((ν' : adjoinInv A (f : K)) : K) = ((ν : A) : K) from rfl, hν]; exact zpow_mem_smul G (hwt iν) k
  refine ⟨⟨hsp R hR ⟨hxR hu.1, h0, hxR hu.2.2⟩, hxsR⟩, hsp x hx hu, hwt, iν, Io, h1, h2, h3, ν',
    congrArg (toAdjoinInv A (f : K)) hν, h4, h5, fun l a' ha => ?_, fun l a' hl ha hn => ?_⟩
  · by_cases hn : a' ∈ Ideal.span ((fun i => toAdjoinInv A (f : K) (xA i)) '' (Io : Set (Fin n)))
    · exact ⟨0, 0, 0, rfl, zero_mem _, by simpa using hn⟩
    obtain ⟨m, a, -, had, ham⟩ := hnum l a' ha hn
    obtain ⟨k, hk⟩ := key _ a had ham
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    refine ⟨k - m * kf, l + (-(k - m * kf)) • wt iν, a' * ((ν' ^ (-(k - m * kf)) : (adjoinInv A (f : K))ˣ) : adjoinInv A (f : K)), ?_,
      G.mul _ _ _ _ ha (hν' _), ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hk - (m : ℤ) * hkf
    · rw [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one, sub_self]
      exact zero_mem _
  · obtain ⟨m, a, hae, had, ham⟩ := hnum l a' ha hn
    obtain ⟨b, hb⟩ := h7 ((m : ℤ) • d + l + (-(m * kf)) • wt iν) (a * ((ν ^ (-(m * kf) : ℤ) : Aˣ) : A))
      (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (m : ℤ) * hkf + hl)
      (G.mul _ _ _ _ had (hνK _)) (fun h => ham ((Ideal.mul_unit_mem_iff_mem _ (Units.isUnit _)).1 h))
    refine ⟨toAdjoinInv A f (f ^ m * ((ν ^ (-(m * kf) : ℤ) : Aˣ) : A) * b), ?_⟩
    have e : a' * toAdjoinInv A f (f ^ m * ((ν ^ (-(m * kf) : ℤ) : Aˣ) : A) * b) - 1 =
        toAdjoinInv A f (a * ((ν ^ (-(m * kf) : ℤ) : Aˣ) : A) * b - 1) := Subtype.ext (by
      show (a' : K) * ((f ^ m * ((ν ^ (-(m * kf) : ℤ) : Aˣ) : A) * b : A) : K) - 1 =
        ((a * ((ν ^ (-(m * kf) : ℤ) : Aˣ) : A) * b - 1 : A) : K)
      push_cast
      rw [hae]; ring)
    rw [e]; exact hmap _ hb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates
