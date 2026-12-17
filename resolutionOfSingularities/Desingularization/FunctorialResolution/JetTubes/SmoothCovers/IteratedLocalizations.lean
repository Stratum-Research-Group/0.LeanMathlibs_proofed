import Desingularization.FunctorialResolution.FormalTubes.ChartGenerators
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes

section

variable {B : Type u} [CommRing B] (J : Ideal B) (j s : B)

theorem isUnit_algebraMap_away : IsUnit (algebraMap B (Localization.Away (algebraMap B (Localization.Away s) j)) j) := by
  rw [IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) j]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable abbrev awayAwayAlgebra :
    Algebra (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) :=
  (IsLocalization.Away.lift j (isUnit_algebraMap_away j s)).toAlgebra

attribute [local instance] awayAwayAlgebra

theorem isScalarTower_away_away : IsScalarTower B (Localization.Away j)
    (Localization.Away (algebraMap B (Localization.Away s) j)) := by
  refine IsScalarTower.of_algebraMap_eq fun b => ?_
  exact (IsLocalization.lift_eq _ b).symm

attribute [local instance] isScalarTower_away_away

theorem isLocalization_away_away : IsLocalization.Away (algebraMap B (Localization.Away j) s)
    (Localization.Away (algebraMap B (Localization.Away s) j)) := by
  exact IsLocalization.Away.commutes (Localization.Away j) (Localization.Away s) _ j s

theorem chartInv_eq : inverseInTarget j (Localization.Away (algebraMap B (Localization.Away s) j)) =
    IsLocalization.Away.invSelf (algebraMap B (Localization.Away s) j) := by
  show algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (IsLocalization.Away.invSelf j) = _
  have h1 : algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (IsLocalization.Away.invSelf j) * algebraMap B (Localization.Away (algebraMap B (Localization.Away s) j)) j = 1 := by
    rw [IsScalarTower.algebraMap_apply B (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) j, ← map_mul, mul_comm,
      IsLocalization.Away.mul_invSelf, map_one]
  have h2 : IsLocalization.Away.invSelf (algebraMap B (Localization.Away s) j) * algebraMap B (Localization.Away (algebraMap B (Localization.Away s) j)) j = 1 := by
    rw [IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) j, mul_comm, IsLocalization.Away.mul_invSelf]
  exact (isUnit_algebraMap_away j s).mul_left_inj.mp (h1.trans h2.symm)

theorem chartMap_mem (x : blowupChart J j) :
    chartToTarget J j (Localization.Away (algebraMap B (Localization.Away s) j)) x ∈
      (blowupChart (J.map (algebraMap B (Localization.Away s)))
        (algebraMap B (Localization.Away s) j)).restrictScalars B := by
  obtain ⟨x, hx⟩ := x
  have hinv : algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (IsLocalization.Away.invSelf j) =
      IsLocalization.Away.invSelf (algebraMap B (Localization.Away s) j) := chartInv_eq j s
  have key : blowupChart J j ≤ Subalgebra.comap (IsScalarTower.toAlgHom B (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)))
      ((blowupChart (J.map (algebraMap B (Localization.Away s))) (algebraMap B (Localization.Away s) j)).restrictScalars B) := by
    apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars, map_mul]
    simp only [IsScalarTower.toAlgHom_apply]
    rw [← IsScalarTower.algebraMap_apply B (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) a, hinv,
      IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) a]
    exact Algebra.subset_adjoin ⟨_, Ideal.mem_map_of_mem _ ha, rfl⟩
  exact key hx

noncomputable abbrev blowupChartAwayAlgebra : Algebra (blowupChart J j)
    (blowupChart (J.map (algebraMap B (Localization.Away s))) (algebraMap B (Localization.Away s) j)) :=
  ((chartToTarget J j (Localization.Away (algebraMap B (Localization.Away s) j))).codRestrict
    ((blowupChart (J.map (algebraMap B (Localization.Away s)))
      (algebraMap B (Localization.Away s) j)).restrictScalars B) (chartMap_mem J j s)).toRingHom.toAlgebra

attribute [local instance] blowupChartAwayAlgebra

theorem blowupChartAwayAlgebra_val (x : blowupChart J j) :
    ((algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away s)))
      (algebraMap B (Localization.Away s) j)) x : blowupChart (J.map (algebraMap B (Localization.Away s)))
      (algebraMap B (Localization.Away s) j)) : Localization.Away (algebraMap B (Localization.Away s) j)) =
      chartToTarget J j (Localization.Away (algebraMap B (Localization.Away s) j)) x := rfl

theorem chartMap_algebraMap (b : B) : chartToTarget J j (Localization.Away (algebraMap B (Localization.Away s) j))
    (algebraMap B _ b) = algebraMap B (Localization.Away (algebraMap B (Localization.Away s) j)) b := by
  exact (chartToTarget J j _).commutes b

theorem isLocalization_blowupChart_away : IsLocalization.Away (algebraMap B (blowupChart J j) s)
    (blowupChart (J.map (algebraMap B (Localization.Away s))) (algebraMap B (Localization.Away s) j)) := by
  have hinv : algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (IsLocalization.Away.invSelf j) =
      IsLocalization.Away.invSelf (algebraMap B (Localization.Away s) j) := chartInv_eq j s
  have key : ∀ z : (Localization.Away (algebraMap B (Localization.Away s) j)), z ∈ Algebra.adjoin (Localization.Away s)
      {x | ∃ a ∈ J.map (algebraMap B (Localization.Away s)),
        x = algebraMap (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) a * IsLocalization.Away.invSelf (algebraMap B (Localization.Away s) j)} →
      ∃ (n : ℕ) (c : blowupChart J j), z * (algebraMap B (Localization.Away (algebraMap B (Localization.Away s) j)) s) ^ n = chartToTarget J j (Localization.Away (algebraMap B (Localization.Away s) j)) c := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨a', ha', rfl⟩ := hz
      obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hx⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) (Localization.Away s)).mp ha'
      have hx' : a' * algebraMap B (Localization.Away s) (s ^ m) = algebraMap B (Localization.Away s) a := hx
      refine ⟨m, ⟨algebraMap B (Localization.Away j) a * IsLocalization.Away.invSelf j,
        Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩, ?_⟩
      show _ = algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (algebraMap B (Localization.Away j) a * IsLocalization.Away.invSelf j)
      rw [map_mul, ← IsScalarTower.algebraMap_apply B (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) a, hinv, ← map_pow,
        IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) (s ^ m), mul_right_comm, ← map_mul, hx',
        ← IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) a]
    | algebraMap r =>
      obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers s) r
      have hr' : r * algebraMap B (Localization.Away s) (s ^ m) = algebraMap B (Localization.Away s) b := hr
      refine ⟨m, algebraMap B (blowupChart J j) b, ?_⟩
      rw [chartMap_algebraMap, ← map_pow, IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) (s ^ m),
        ← map_mul, hr', ← IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) b]
    | add x y _ _ h1 h2 =>
      obtain ⟨n1, c1, h1⟩ := h1
      obtain ⟨n2, c2, h2⟩ := h2
      refine ⟨n1 + n2, c1 * (algebraMap B (blowupChart J j) s) ^ n2 + c2 * (algebraMap B (blowupChart J j) s) ^ n1, ?_⟩
      simp only [map_add, map_mul, map_pow, chartMap_algebraMap]
      rw [← h1, ← h2]
      ring
    | mul x y _ _ h1 h2 =>
      obtain ⟨n1, c1, h1⟩ := h1
      obtain ⟨n2, c2, h2⟩ := h2
      refine ⟨n1 + n2, c1 * c2, ?_⟩
      rw [map_mul, ← h1, ← h2]
      ring
  have hb : ∀ b : B, algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away s))) (algebraMap B (Localization.Away s) j)) (algebraMap B (blowupChart J j) b) =
      algebraMap (Localization.Away s) (blowupChart (J.map (algebraMap B (Localization.Away s))) (algebraMap B (Localization.Away s) j)) (algebraMap B (Localization.Away s) b) := by
    intro b
    apply Subtype.ext
    rw [blowupChartAwayAlgebra_val, chartMap_algebraMap]
    exact IsScalarTower.algebraMap_apply B (Localization.Away s) (Localization.Away (algebraMap B (Localization.Away s) j)) b
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · rw [hb]
    exact (IsLocalization.Away.algebraMap_isUnit s).map _
  · intro y
    obtain ⟨n, c, hc⟩ := key y.1 y.2
    refine ⟨n, c, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, blowupChartAwayAlgebra_val, blowupChartAwayAlgebra_val,
      chartMap_algebraMap]
    exact hc
  · intro a b hab
    have h' := congrArg Subtype.val hab
    rw [blowupChartAwayAlgebra_val, blowupChartAwayAlgebra_val] at h'
    have h'' : algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (a : Localization.Away j) =
        algebraMap (Localization.Away j) (Localization.Away (algebraMap B (Localization.Away s) j)) (b : Localization.Away j) := h'
    have := isLocalization_away_away j s
    obtain ⟨⟨_, n, rfl⟩, hc⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap B (Localization.Away j) s)) h''
    refine ⟨n, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    exact hc

end

theorem localizationAtPrime_equiv_of_away {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (u : R)
    [IsLocalization.Away u A] (P : Ideal A) [P.IsPrime] (Q1 : Ideal R) [Q1.IsPrime]
    (h1 : P.comap (algebraMap R A) = Q1) :
    Nonempty (Localization.AtPrime Q1 ≃+* Localization.AtPrime P) := by
  subst h1
  have : IsLocalization.AtPrime (Localization.AtPrime P) (P.comap (algebraMap R A)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers u)
      (Localization.AtPrime P) P
  exact ⟨(IsLocalization.algEquiv (P.comap (algebraMap R A)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R A))) (Localization.AtPrime P)).toRingEquiv⟩

theorem regularOver_of_cover {B : Type u} [CommRing B] (J : Ideal B) (T : B) {n : ℕ} (s : Fin n → B)
    (hcov : Ideal.span (Set.range s) ⊔ Ideal.span {T} = ⊤)
    (h : ∀ m, RegularOverParameter (J.map (algebraMap B (Localization.Away (s m))))
      (algebraMap B (Localization.Away (s m)) T)) : RegularOverParameter J T := by
  intro j hj Q hTQ
  have hex : ∃ m, algebraMap B (blowupChart J j) (s m) ∉ Q.asIdeal := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hle : Ideal.span (Set.range s) ⊔ Ideal.span {T} ≤ Q.asIdeal.comap (algebraMap B (blowupChart J j)) := by
      refine sup_le ((Ideal.span_le).mpr ?_) ((Ideal.span_le).mpr ?_)
      · rintro _ ⟨m, rfl⟩
        exact hcon m
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hTQ
    rw [hcov, top_le_iff] at hle
    exact Ideal.comap_ne_top _ Q.isPrime.ne_top hle
  obtain ⟨m, hm⟩ := hex
  letI := awayAwayAlgebra j (s m)
  have := isScalarTower_away_away j (s m)
  letI := blowupChartAwayAlgebra J j (s m)
  have hloc := isLocalization_blowupChart_away J j (s m)
  have hdisj : Disjoint (Submonoid.powers (algebraMap B (blowupChart J j) (s m)) : Set (blowupChart J j)) Q.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem _ Q.isPrime.isRadical).mpr hm
  have hP : (Q.asIdeal.map (algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (algebraMap B (blowupChart J j) (s m))) _
      Q.asIdeal Q.isPrime hdisj
  have hcomap : (Q.asIdeal.map (algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)))).comap (algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j))) =
      Q.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (algebraMap B (blowupChart J j) (s m))) _
      Q.isPrime hdisj
  have hmem : algebraMap (Localization.Away (s m)) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)) (algebraMap B (Localization.Away (s m)) T) ∈
      Q.asIdeal.map (algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j))) := by
    have heq : algebraMap (Localization.Away (s m)) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)) (algebraMap B (Localization.Away (s m)) T) =
        algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)) (algebraMap B (blowupChart J j) T) := by
      apply Subtype.ext
      rw [blowupChartAwayAlgebra_val, chartMap_algebraMap]
      exact (IsScalarTower.algebraMap_apply B (Localization.Away (s m)) (Localization.Away (algebraMap B (Localization.Away (s m)) j)) T).symm
    rw [heq]
    exact Ideal.mem_map_of_mem _ hTQ
  have hreg := h m (algebraMap B (Localization.Away (s m)) j) (Ideal.mem_map_of_mem _ hj) ⟨_, hP⟩ hmem
  obtain ⟨e⟩ := localizationAtPrime_equiv_of_away (algebraMap B (blowupChart J j) (s m))
    (Q.asIdeal.map (algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)))) Q.asIdeal hcomap
  exact IsRegularLocalRing.of_ringEquiv e.symm

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
