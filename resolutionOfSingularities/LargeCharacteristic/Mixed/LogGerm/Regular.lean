import LargeCharacteristic.Mixed.LogGerm.Optimal
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.RegularForward
import LargeCharacteristic.Mixed.LogGerm.RegularSupport
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logRegular_charP {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ}
    (hres : ringChar (ResidueField R) = p) (h0 : ((p : ℕ) : R) = 0) : CharP R p := by
  constructor
  intro n
  constructor
  · intro hn
    have h := congrArg (residue R) hn
    rw [map_natCast, map_zero] at h
    rw [← hres]
    exact (ringChar.spec (ResidueField R) n).mp h
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, h0, zero_mul]

private theorem logRegular_charP_residue {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ}
    (hres : ringChar (ResidueField R) = p) : CharP (ResidueField R) p := by
  have := ringChar.charP (ResidueField R)
  rwa [hres] at this

private theorem logRegular_genericRank_eq_one {σ κ R : Type*} [Fintype σ] [Field κ] [CommRing R]
    (ψ : MvPowerSeries σ κ →+* R) (hψ : Function.Bijective ψ) :
    (letI := ψ.toModule; genericRank (MvPowerSeries σ κ) R) = 1 := by
  let := ψ.toModule
  have : IsDomain (MvPowerSeries σ κ) := NoZeroDivisors.to_isDomain _
  let L : MvPowerSeries σ κ →ₗ[MvPowerSeries σ κ] R :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun a b => map_mul ψ a b }
  let E := LinearEquiv.ofBijective L hψ
  have : Module.Free (MvPowerSeries σ κ) R := Module.Free.of_equiv E
  have : Module.Finite (MvPowerSeries σ κ) R := Module.Finite.equiv E
  rw [genericRank_eq_finrank, ← E.finrank_eq, Module.finrank_self]

private theorem logRegular_isLocalHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Bijective f) : IsLocalHom f :=
  ⟨fun a ha => (isUnit_map_iff (RingEquiv.ofBijective f hf) a).mp ha⟩

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

private theorem logRegular_one_le_mu {R : Type u} [CommRing R] [IsLocalRing R] (hR : IsClassDD R) :
    1 ≤ ClassDD.mu R := by
  obtain ⟨n, φ, hφ, -⟩ := hR.exists_projection
  obtain ⟨n', φ', hφ', hr⟩ := Nat.sInf_mem (s := {r : ℕ | ∃ (n : ℕ)
    (φ : MvPowerSeries (Fin n) (ResidueField R) →+* R), IsProjection R φ ∧ projectionRank R φ = r})
    ⟨_, n, φ, hφ, rfl⟩
  unfold ClassDD.mu
  rw [← hr]
  have : IsDomain (MvPowerSeries (Fin n') (ResidueField R)) := NoZeroDivisors.to_isDomain _
  let := φ'.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n') (ResidueField R)) R := hφ'.finite
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  unfold projectionRank at h0
  obtain ⟨r, hr0, hrk⟩ :=
    (genericRank_eq_zero_iff (R := MvPowerSeries (Fin n') (ResidueField R)) (E := R)).mp h0
  apply hr0
  apply hφ'.injective
  have h1 := hrk 1
  rw [Algebra.smul_def, mul_one] at h1
  rw [map_zero]
  exact h1

theorem logMu_pos (hD : IsLogGerm D e p₀ N₀) : 1 ≤ logMu D e := by
  obtain ⟨_, hDD⟩ := logStratum_isClassDD hD
  exact (logRegular_one_le_mu hDD).trans (logStratum_mu_le hD)

private theorem logRegular_mu_le_one_zero (hD : IsLogGerm D e p₀ N₀) (hs : s = 0)
    (hR : IsRegularLocalRing D) : ClassDD.mu D ≤ 1 := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  set p := ringChar (ResidueField D) with hp
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have h0 : ((p : ℕ) : D) = 0 := by
    rcases hD.vertical with h | ⟨hs', -⟩
    · exact h
    · omega
  have : CharP D p := logRegular_charP hp.symm h0
  have : CharP (ResidueField D) p := logRegular_charP_residue hp.symm
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D)
  obtain ⟨n, t, hn, ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal D
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal D) t htm
  have hbij := cohen_bijective ι hι hn t ht Φ hΦ hΦX
  have hproj : IsProjection D Φ :=
    { injective := hbij.1
      isLocalHom := logRegular_isLocalHom Φ hbij
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦ c
        rw [RingHom.comp_apply] at h
        rw [h, hι]
      finite := RingHom.Finite.of_surjective Φ hbij.2 }
  calc ClassDD.mu D ≤ projectionRank D Φ := ClassDD.mu_le hproj
    _ = 1 := by
      unfold projectionRank
      exact logRegular_genericRank_eq_one Φ hbij

private theorem logRegular_one_mem_ranks (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s)
    (hR' : IsRegularLocalRing (D ⧸ Ideal.span (Set.range e))) :
    1 ∈ logMuRanks D e := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  set p := ringChar (ResidueField D) with hp
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  set j : Fin s := ⟨0, hs⟩ with hj
  set J := Ideal.span {e j} with hJ
  set I := Ideal.span (Set.range e) with hI
  have hIm : I ≤ maximalIdeal D :=
    Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hD.mem_maximalIdeal k)
  have hJI : J ≤ I := Ideal.span_le.mpr (by
    rintro _ rfl
    exact Ideal.subset_span ⟨j, rfl⟩)
  have hJm : J ≤ maximalIdeal D := hJI.trans hIm
  have hJne : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hJm
  have : IsLocalRing (D ⧸ J) := sepFinite_quotient_isLocalRing J hJne
  have : IsAdicComplete (maximalIdeal (D ⧸ J)) (D ⧸ J) := sepFinite_quotient_isAdicComplete J hJne
  have hmapm : (maximalIdeal D).map (Ideal.Quotient.mk J) = maximalIdeal (D ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmemJ : ∀ z : D, Ideal.Quotient.mk J z ∈ maximalIdeal (D ⧸ J) ↔ z ∈ maximalIdeal D := by
    intro z
    constructor
    · intro hz
      rw [← hmapm, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      have hd : z - y ∈ J := by
        rw [← Ideal.Quotient.eq]
        exact hyz.symm
      have := (maximalIdeal D).add_mem hy (hJm hd)
      simpa using this
    · intro hz
      rw [← hmapm]
      exact Ideal.mem_map_of_mem _ hz

  have h0 : ((p : ℕ) : D ⧸ J) = 0 := by
    rcases hD.vertical with h | ⟨-, h⟩
    · rw [← map_natCast (Ideal.Quotient.mk J), h, map_zero]
    · rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
      exact h j
  have hresJ : CharP (ResidueField (D ⧸ J)) p := by
    constructor
    intro n
    rw [← map_natCast (residue (D ⧸ J)), residue_eq_zero_iff, ← map_natCast (Ideal.Quotient.mk J),
      hmemJ, ← residue_eq_zero_iff, map_natCast]
    exact ringChar.spec (ResidueField D) n
  have hringJ : ringChar (ResidueField (D ⧸ J)) = p := ringChar.eq (ResidueField (D ⧸ J)) p
  have : CharP (D ⧸ J) p := logRegular_charP hringJ h0
  have : CharP (ResidueField (D ⧸ J)) p := hresJ
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D ⧸ J)

  have := hR'
  obtain ⟨n, tb, hn, htb⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal (D ⧸ I)
  let t : Fin n → D := fun i => (Ideal.Quotient.mk_surjective (tb i)).choose
  have ht : ∀ i, Ideal.Quotient.mk I (t i) = tb i :=
    fun i => (Ideal.Quotient.mk_surjective (tb i)).choose_spec
  have hdimD : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞) := by
    rw [← hD.dim_quotient, hn]
    push_cast
    rfl
  have htm : ∀ i, t i ∈ maximalIdeal D := by
    intro i
    by_contra hti
    have hu : IsUnit (Ideal.Quotient.mk I (t i)) :=
      ((IsLocalRing.notMem_maximalIdeal.mp hti)).map _
    rw [ht i] at hu
    have : tb i ∈ maximalIdeal (D ⧸ I) := htb ▸ Ideal.subset_span ⟨i, rfl⟩
    exact this hu
  have hmD : maximalIdeal D = Ideal.span (Set.range t ∪ Set.range e) := by
    apply le_antisymm
    · intro z hz
      have hz' : Ideal.Quotient.mk I z ∈ Ideal.span (Set.range tb) := by
        rw [htb, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ hz
      have hmap : (Ideal.span (Set.range t)).map (Ideal.Quotient.mk I) = Ideal.span (Set.range tb) := by
        rw [Ideal.map_span, ← Set.range_comp]
        congr 1
        ext y
        simp [ht]
      rw [← hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz'
      obtain ⟨y, hy, hyz⟩ := hz'
      have hd : z - y ∈ I := by
        rw [← Ideal.Quotient.eq]
        exact hyz.symm
      rw [Ideal.span_union]
      have : z = y + (z - y) := by ring
      rw [this]
      exact Submodule.add_mem_sup hy hd
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · exact htm i
      · exact hD.mem_maximalIdeal k

  let y : Fin n ⊕ {k : Fin s // k ≠ j} → D ⧸ J :=
    Sum.elim (fun i => Ideal.Quotient.mk J (t i)) (fun k => Ideal.Quotient.mk J (e k))
  have hej : Ideal.Quotient.mk J (e j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hspan : Ideal.span (Set.range y) = maximalIdeal (D ⧸ J) := by
    rw [← hmapm, hmD, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨(i | k), rfl⟩
      · exact Ideal.subset_span ⟨t i, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact Ideal.subset_span ⟨e k, Or.inr ⟨k, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨z, (⟨i, rfl⟩ | ⟨k, rfl⟩), rfl⟩
      · exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
      · by_cases hk : k = j
        · rw [hk, hej]
          exact zero_mem _
        · exact Ideal.subset_span ⟨Sum.inr ⟨k, hk⟩, rfl⟩
  have hc : Fintype.card {k : Fin s // k ≠ j} = s - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  set n' := Fintype.card (Fin n ⊕ {k : Fin s // k ≠ j}) with hn'
  have hcard : n' + 1 = n + s := by
    rw [hn', Fintype.card_sum, Fintype.card_fin, hc]
    omega
  have hle : ringKrullDim (D ⧸ J) ≤ (n' : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal (D ⧸ J)).trans ?_
    rw [← hspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := D ⧸ J) (Set.finite_range y)
    have h2 : (Set.range y).ncard ≤ n' := by
      have : Set.range y = ((Finset.univ.image y : Finset (D ⧸ J)) : Set (D ⧸ J)) := by simp
      rw [this, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp [hn'])
    exact_mod_cast h1.trans h2
  have hge : ((n + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ J) + 1 := by
    rw [← hdimD, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one (hD.mem_maximalIdeal j)
  have hdimJ : ringKrullDim (D ⧸ J) = (n' : WithBot ℕ∞) := by
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ J) := ringKrullDim_nonneg_of_nontrivial
    obtain ⟨x, hx⟩ : ∃ x : ℕ∞, ringKrullDim (D ⧸ J) = x :=
      WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot (by simp) h0) |>.imp fun _ h => h.symm
    rw [hx] at hle hge ⊢
    have hxt : x ≠ ⊤ := by
      rintro rfl
      have h6 : (⊤ : ℕ∞) ≤ (n' : ℕ∞) := by exact_mod_cast hle
      exact absurd (top_le_iff.mp h6) (ENat.natCast_ne_top n')
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hxt
    have h3 : n + s ≤ k + 1 := by exact_mod_cast hge
    have h4 : k ≤ n' := by exact_mod_cast hle
    have h5 : k = n' := by omega
    rw [h5]
    rfl

  let eσ := Fintype.equivFin (Fin n ⊕ {k : Fin s // k ≠ j})
  let t' : Fin n' → D ⧸ J := fun i => y (eσ.symm i)
  have hrange : Set.range t' = Set.range y := eσ.symm.surjective.range_comp y
  have hspan' : Ideal.span (Set.range t') = maximalIdeal (D ⧸ J) := by rw [hrange, hspan]
  have ht'm : ∀ i, t' i ∈ maximalIdeal (D ⧸ J) := fun i => hspan' ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal (D ⧸ J)) t' ht'm
  have hbij := cohen_bijective ι hι hdimJ t' hspan' Φ hΦ hΦX
  let ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) (ResidueField (D ⧸ J)) →+* D ⧸ J :=
    Φ.comp (MvPowerSeries.renameEquiv (ResidueField (D ⧸ J)) eσ).toRingEquiv.toRingHom
  have hψbij : Function.Bijective ψ :=
    hbij.comp (MvPowerSeries.renameEquiv (ResidueField (D ⧸ J)) eσ).bijective
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := by
    intro c
    have h := RingHom.congr_fun hΦ c
    rw [RingHom.comp_apply] at h
    show Φ ((MvPowerSeries.renameEquiv (ResidueField (D ⧸ J)) eσ) (MvPowerSeries.C c)) = ι c
    have hr : (MvPowerSeries.renameEquiv (ResidueField (D ⧸ J)) eσ) (MvPowerSeries.C c) =
        MvPowerSeries.C c := MvPowerSeries.rename_C (⇑eσ) c
    rw [hr]
    exact h
  have hψX : ∀ v, ψ (MvPowerSeries.X v) = y v := by
    intro v
    show Φ ((MvPowerSeries.renameEquiv (ResidueField (D ⧸ J)) eσ) (MvPowerSeries.X v)) = y v
    have hr : (MvPowerSeries.renameEquiv (ResidueField (D ⧸ J)) eσ) (MvPowerSeries.X v) =
        MvPowerSeries.X (eσ v) := MvPowerSeries.rename_X (⇑eσ) v
    rw [hr, hΦX]
    simp only [t', Equiv.symm_apply_apply]
  refine ⟨j, ResidueField (D ⧸ J), inferInstance, n, ψ, hdimD, hψbij.1,
    RingHom.Finite.of_surjective ψ hψbij.2, ?_, ?_, ?_, ⟨t, fun i => (hψX (Sum.inl i)).symm, 0, ?_⟩,
    (logRegular_genericRank_eq_one ψ hψbij).symm⟩
  · intro z
    rw [hmapm]
    refine ⟨residue (D ⧸ J) z, ?_, ?_⟩
    · dsimp only
      rw [hψC, ← residue_eq_zero_iff, map_sub, hι, sub_self]
    · intro c hc
      rw [hψC, ← residue_eq_zero_iff, map_sub, hι, sub_eq_zero] at hc
      exact hc.symm
  · intro i
    rw [hψX, hmapm]
    exact (hmemJ (t i)).mpr (htm i)
  · intro k
    exact hψX (Sum.inr k)
  · rw [zero_add, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top, hmD, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨z, (⟨i, rfl⟩ | ⟨k, rfl⟩), rfl⟩
      · exact Ideal.subset_span ⟨i, rfl⟩
      · have : logStratumMk D e (e k) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩)
        rw [this]
        exact zero_mem _
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨t i, Or.inl ⟨i, rfl⟩, rfl⟩

theorem logMu_eq_one_iff (hD : IsLogGerm D e p₀ N₀) :
    logMu D e = 1 ↔ IsRegularLocalRing D ∧ IsRegularLocalRing (D ⧸ Ideal.span (Set.range e)) := by
  constructor
  · intro h1
    exact logRegularForward_forward hD h1
  · rintro ⟨hR, hR'⟩
    refine le_antisymm ?_ (logMu_pos hD)
    unfold logMu
    split_ifs with hs
    · exact logRegular_mu_le_one_zero hD hs hR
    · exact Nat.sInf_le (logRegular_one_mem_ranks hD (Nat.pos_of_ne_zero hs) hR')

theorem logMu_eq_one_of_regular [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s)
    (h0 : logEpStar D e g g = 0) [(logPStar D e g g).IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (logPStar D e g g))) :
    logMu D e = 1 :=
  le_antisymm (logRegularSupport_mu_le_one g hg hD hs h0 hreg) (logMu_pos hD)

end LargeCharacteristic.Mixed

end
