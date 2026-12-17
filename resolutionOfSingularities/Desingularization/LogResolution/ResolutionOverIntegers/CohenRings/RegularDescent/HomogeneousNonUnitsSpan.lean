import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.UnitOfEachUnitWeight
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_unit_last_weight_dvd_of_unit_weights (hb : ChartAxioms Λ) (hg : GradingProperties Λ) {j : ℕ} (G : TorusGrading Λ K (j + 1)) {B x : Subalgebra Λ K} (hBi : G.IsHomogeneous B)
    (hxB : x ∈ spec B) (hU : HasUnitOfEachUnitWeight G B x) {r : ℕ} (hr : 1 ≤ r)
    (hu : ∃ (d0 : Fin j → ℤ) (u : K), u ∈ G.pc (Fin.snoc d0 (r : ℤ)) ∧ IsUnitIn x u) :
    ∃ (d : ℕ) (ν : K) (wν : Fin (j + 1) → ℤ), 0 < d ∧ ν ∈ B ∧ ν ≠ 0 ∧ ν⁻¹ ∈ B ∧ ν ∈ G.pc wν ∧
      wν (Fin.last j) = d ∧ ∀ (l : Fin (j + 1) → ℤ) (a : K), a ∈ B → a ∈ G.pc l → IsUnitIn x a → (d : ℤ) ∣ l (Fin.last j) := by
  classical
  obtain ⟨d0, u, hu1, hux⟩ := hu
  obtain ⟨h, hhB, ⟨wh, hwh⟩, hhx, hhu⟩ := exists_homogeneous_denominator hg hBi hxB hux.1 ⟨_, hu1⟩
  obtain ⟨z1, hz1B, hz1w, hz10, hz1i⟩ := hU wh h hhB hwh hhx
  obtain ⟨z2, hz2B, hz2w, hz20, hz2i⟩ := hU (wh + Fin.snoc d0 (r : ℤ)) (h * u) hhu (G.mul _ _ _ _ hwh hu1)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul hhx hux)
  have hzw : z2 * z1⁻¹ ∈ G.pc (Fin.snoc d0 (r : ℤ)) := by
    have := G.mul _ _ _ _ hz2w (G.inv _ _ hz1w)
    rwa [add_neg_cancel_comm] at this
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ ν ∈ B, ν ≠ 0 ∧ ν⁻¹ ∈ B ∧ ∃ w : Fin (j + 1) → ℤ, ν ∈ G.pc w ∧ w (Fin.last j) = n :=
    ⟨r, hr, z2 * z1⁻¹, B.mul_mem hz2B hz1i, mul_ne_zero hz20 (inv_ne_zero hz10),
      by rw [mul_inv, inv_inv]; exact B.mul_mem hz2i hz1B, _, hzw, by simp⟩
  obtain ⟨hd0, ν, hνB, hν0, hνi, wν, hνw, hνd⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ν, wν, hd0, hνB, hν0, hνi, hνw, hνd, ?_⟩
  intro l a haB hal hax
  obtain ⟨y, hyB, hyl, hy0, hyi⟩ := hU l a haB hal hax
  have hzp : ∀ k : ℤ, ν ^ k ∈ B ∧ (ν ^ k)⁻¹ ∈ B ∧ ν ^ k ∈ G.pc (k • wν) := by
    intro k
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simp only [zpow_natCast, natCast_zsmul]
      exact ⟨B.pow_mem hνB n, by rw [← inv_pow]; exact B.pow_mem hνi n, pow_mem_piece G hνw n⟩
    · simp only [zpow_neg, zpow_natCast, inv_inv, neg_smul, natCast_zsmul]
      exact ⟨by rw [← inv_pow]; exact B.pow_mem hνi n, B.pow_mem hνB n, G.inv _ _ (pow_mem_piece G hνw n)⟩
  set D : ℤ := (Nat.find hex : ℤ) with hD
  have hDpos : 0 < D := Int.natCast_pos.2 hd0
  set q := l (Fin.last j) / D with hq
  set ρ := l (Fin.last j) % D with hρ
  have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hDpos.ne'
  have hρd : ρ < D := Int.emod_lt_of_pos _ hDpos
  by_contra hnd
  have hρne : ρ ≠ 0 := fun h' => hnd (Int.dvd_of_emod_eq_zero h')
  obtain ⟨hq1, hq2, hq3⟩ := hzp (-q)
  have hy' : y * ν ^ (-q) ∈ G.pc (l + (-q) • wν) := G.mul _ _ _ _ hyl hq3
  have hlast : (l + (-q) • wν) (Fin.last j) = ρ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hνd]
    have := Int.mul_ediv_add_emod (l (Fin.last j)) D
    rw [← hq, ← hρ] at this
    linarith
  have hS : 0 < ρ.toNat ∧ ∃ ν' ∈ B, ν' ≠ 0 ∧ ν'⁻¹ ∈ B ∧ ∃ w : Fin (j + 1) → ℤ, ν' ∈ G.pc w ∧
      w (Fin.last j) = (ρ.toNat : ℤ) :=
    ⟨by omega, y * ν ^ (-q), B.mul_mem hyB hq1, mul_ne_zero hy0 (zpow_ne_zero _ hν0),
      by rw [mul_inv]; exact B.mul_mem hyi hq2, _, hy', by rw [hlast]; omega⟩
  exact Nat.find_min hex (show ρ.toNat < Nat.find hex by omega) hS
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def HomogeneousNonUnitsMemSpan {n : ℕ} (G : TorusGrading Λ K n) (B x : Subalgebra Λ K) {r : ℕ} (x' : Fin r → K) : Prop :=
  ∀ (l : Fin n → ℤ) (a : K), a ∈ B → a ∈ G.pc l → ¬ IsUnitIn x a → a ∈ spanIn B (Set.range x')

theorem mem_spanIn_away_of_pow_mul_mem {B : Subalgebra Λ K} {s a : K} (hsB : s ∈ B) (hs0 : s ≠ 0) {k : ℕ} {S : Set K}
    (h : s ^ k * a ∈ spanIn B S) : a ∈ spanIn (away B s) S := by
  have hle : B ≤ away B s := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B s
  have h1 : s ^ k * a ∈ spanIn (away B s) S := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.spanIn_mono hle h
  have hsi : s⁻¹ ^ k ∈ away B s := (away B s).pow_mem (Algebra.subset_adjoin (Or.inr rfl)) k
  have := Submodule.smul_mem (Submodule.span (away B s) S) (⟨s⁻¹ ^ k, hsi⟩ : away B s) h1
  have e : (⟨s⁻¹ ^ k, hsi⟩ : away B s) • (s ^ k * a) = a := by
    show s⁻¹ ^ k * (s ^ k * a) = a
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  rw [e] at this
  exact this

theorem homogeneousNonUnitsMemSpan_away {n : ℕ} {G : TorusGrading Λ K n} {B x : Subalgebra Λ K} {r : ℕ} {x' : Fin r → K}
    (hN : HomogeneousNonUnitsMemSpan G B x x') {h : K} (hhB : h ∈ B) (hh : IsHomogeneous G h) (hhx : IsUnitIn x h) (hxB : away B h ≤ x) :
    HomogeneousNonUnitsMemSpan G (away B h) x x' := by
  intro l a ha hal hax
  have h0 : h ≠ 0 := hhx.2.1
  obtain ⟨k, hk⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hhB h0).1 ha
  obtain ⟨wh, hwh⟩ := hh
  refine mem_spanIn_away_of_pow_mul_mem hhB h0 (hN _ _ hk (G.mul _ _ _ _ (pow_mem_piece G hwh k) hal) fun hu => hax ?_)
  have hu' : IsUnitIn x (a * h ^ k) := by rwa [mul_comm] at hu
  exact isUnitIn_left_of_mul hu' (hxB ha) (hxB ((away B h).pow_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B h hhB) k))

theorem exists_isHomogeneous_unit_mul_mem_spanIn (hb : ChartAxioms Λ) (hg : GradingProperties Λ) {n : ℕ} (G : TorusGrading Λ K n) {B x y : Subalgebra Λ K}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B) (hBi : G.IsHomogeneous B) (hyB : y ∈ spec B)
    (hiso : ∀ (l : Fin n → ℤ) (a : K), a ∈ B → a ∈ G.pc l → (IsUnitIn y a ↔ IsUnitIn x a)) {r : ℕ} (x' : Fin r → K)
    (hx'h : ∀ i, IsHomogeneous G (x' i)) (hmax : ∀ a ∈ y, ¬ IsUnitIn y a → a ∈ spanIn y (Set.range x')) :
    ∃ s ∈ B, IsHomogeneous G s ∧ IsUnitIn x s ∧ ∀ (l : Fin n → ℤ) (a : K), a ∈ B → a ∈ G.pc l → ¬ IsUnitIn x a →
      s * a ∈ spanIn B (Set.range x') := by
  classical
  obtain ⟨hBN, -, -, -⟩ := hb.chart hB
  set S : Set K := {a | a ∈ B ∧ IsHomogeneous G a ∧ ¬ IsUnitIn x a} with hSdef
  obtain ⟨T, hTS, hTf, hTeq⟩ := hb.fin_span hBN (fun a (ha : a ∈ S) => ha.1)
  have hBy : B ≤ y := (hb.spec_iff.1 hyB).2.1
  have hden : ∀ t ∈ T, ∃ b ∈ B, IsHomogeneous G b ∧ IsUnitIn y b ∧ b * t ∈ spanIn B (Set.range x') := by
    intro t ht
    obtain ⟨htB, ⟨wt, hwt⟩, htx⟩ := hTS ht
    have hty : ¬ IsUnitIn y t := fun hu => htx ((hiso wt t htB hwt).1 hu)
    exact hg.denom hBi hyB (by rintro _ ⟨i, rfl⟩; exact hx'h i) ⟨wt, hwt⟩ (hmax t (hBy htB) hty)
  choose! b hbB hbh hby hbt using hden
  have hbx : ∀ t ∈ T, IsUnitIn x (b t) := fun t ht => by
    obtain ⟨w, hw⟩ := hbh t ht
    exact (hiso w _ (hbB t ht) hw).1 (hby t ht)
  set s : K := ∏ t ∈ hTf.toFinset, b t with hs
  have hsB : s ∈ B := B.prod_mem fun t ht => hbB t (hTf.mem_toFinset.1 ht)
  have hsh : IsHomogeneous G s := Finset.prod_induction _ (IsHomogeneous G) (fun a c ha hc => isHomogeneous_mul ha hc) ⟨0, G.one⟩
    (fun t ht => hbh t (hTf.mem_toFinset.1 ht))
  have hsx : IsUnitIn x s := Finset.prod_induction _ (IsUnitIn x) (fun a c ha hc => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul ha hc)
    ⟨x.one_mem, one_ne_zero, by rw [inv_one]; exact x.one_mem⟩ (fun t ht => hbx t (hTf.mem_toFinset.1 ht))
  have hst : ∀ t ∈ T, s * t ∈ spanIn B (Set.range x') := by
    intro t ht
    have ht' : t ∈ hTf.toFinset := hTf.mem_toFinset.2 ht
    have hQB : (∏ t' ∈ hTf.toFinset.erase t, b t') ∈ B :=
      B.prod_mem fun t' ht'' => hbB t' (hTf.mem_toFinset.1 (Finset.mem_of_mem_erase ht''))
    rw [hs, ← Finset.prod_erase_mul _ _ ht', mul_assoc]
    have := Submodule.smul_mem (Submodule.span B (Set.range x')) (⟨_, hQB⟩ : B) (hbt t ht)
    exact this
  have hle : Submodule.span B T ≤ (Submodule.span B (Set.range x')).comap (LinearMap.mulLeft B s) :=
    Submodule.span_le.2 fun t ht => by
      show (LinearMap.mulLeft B s) t ∈ Submodule.span B (Set.range x')
      rw [LinearMap.mulLeft_apply]; exact hst t ht
  refine ⟨s, hsB, hsh, hsx, fun l a ha hal hax => ?_⟩
  have haS : a ∈ spanIn B S := Submodule.subset_span ⟨ha, ⟨l, hal⟩, hax⟩
  rw [← hTeq] at haS
  have := hle haS
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
  exact this
end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem frobenius_quotient_finite (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {A : Type*} [CommRing A] [Algebra Λ A]
    [Algebra.FiniteType Λ A] (I : Ideal A) (hI : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A c ∈ I) [CharP (A ⧸ I) p] :
    (frobenius (A ⧸ I) p).Finite := by
  have hκ : (frobenius κ p).Finite :=
    MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p _ ((isPBasis_iff_isPBasisOfRing _).1 hB.pbasis)
  let eκ : ResidueField Λ ≃+* κ :=
    (Ideal.quotEquivOfEq hB.red_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hB.red_surj)
  haveI : CharP (ResidueField Λ) p := charP_of_injective_ringHom (f := (eκ.symm : κ →+* ResidueField Λ))
    eκ.symm.injective p
  have hres : (frobenius (ResidueField Λ) p).Finite := frobenius_finite_of_ringEquiv p eκ.symm hκ
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition.frobenius_finite_of_finiteType (p := p) (residueFieldToQuotient I hI) (residueFieldToQuotient_finiteType I hI) hres
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
