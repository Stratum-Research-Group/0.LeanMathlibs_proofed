import Foliation.AllRanks.Global.FieldCriterion.ClosedPointFieldComparison
import Foliation.AllRanks.Global.FieldCriterion.DecompositionGroupFixesEtale
import Foliation.AllRanks.Global.FieldCriterion.ZariskiMainGoingUpSubalgebras
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitStandardEtale
import Foliation.AllRanks.Global.KummerCharts.KummerChartFinite
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.FieldCriterion.ChartsAreEtaleCharts
import Foliation.AllRanks.Global.Stages.FibreEtaleLocalization

noncomputable section
universe u
namespace Foliation.AllRanks.Global.FieldCriterion
open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Classical
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isNormalDomE_of_fg_isIntegrallyClosed (R : Subalgebra k E) (hfg : R.FG) (hR : IsIntegrallyClosed R) :
    Stages.IsNormalDomE R := by
  refine ⟨hfg, ?_⟩
  rintro x ⟨a, ha, b, hb, hb0, rfl⟩ hint
  have hinj : Function.Injective (Algebra.ofId R E) := Subtype.val_injective
  let φ : FractionRing R →ₐ[R] E := IsFractionRing.liftAlgHom (K := FractionRing R) (g := Algebra.ofId R E) hinj
  have hbR : (⟨b, hb⟩ : R) ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))
  let z : FractionRing R := IsLocalization.mk' (FractionRing R) (⟨a, ha⟩ : R) ⟨⟨b, hb⟩, hbR⟩
  have hφz : φ z = a / b := by
    simp only [z, φ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
    rfl
  have hzi : IsIntegral R z := by
    rw [← isIntegral_algHom_iff φ φ.toRingHom.injective, hφz]; exact hint
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hR hzi
  have hyE : (y : E) = a / b := by
    rw [← hφz, ← hy]; exact (φ.commutes y).symm
  rw [← hyE]; exact y.2

theorem exists_const_sub_mem_nonUnits_of_isClosedPointIn [IsAlgClosed k] {K : IntermediateField k E} (Y : Model k K) (x A₀ : Subalgebra k K)
    (hx : IsClosedPointIn Y x) (hA₀ : IsAffineChart A₀) (hsub : spec A₀ ⊆ Y) (hxA : x ∈ spec A₀) :
    ∀ b ∈ A₀, ∃ c : k, b - algebraMap k K c ∈ nonUnits x := by
  obtain ⟨p, hp, rfl⟩ := hxA
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hmY : Desingularization.LogRegularModels.localizationAt A₀ m ∈ Y := hsub ⟨m, hm.isPrime, rfl⟩
  have hle : Desingularization.LogRegularModels.localizationAt A₀ m ≤ Desingularization.LogRegularModels.localizationAt A₀ p := by
    apply Algebra.adjoin_mono
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨b, fun h => hb (hpm h), rfl⟩
  have heq := hx.2 _ hmY hle
  have hpm' : m = p := by
    apply le_antisymm _ hpm
    intro b hb
    by_contra hbp
    have hinv : (b : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A₀ m := heq ▸ InvariantIdeals.inv_mem_localizationAt_of_not_mem b hbp
    obtain ⟨a, s, hs, e⟩ := (InvariantIdeals.mem_localizationAt_iff_div hm.isPrime).1 hinv
    have hb0 : (b : K) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hbp
    have hs0 : (s : K) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hs
    have e2 : (s : K) = a * b := by
      calc (s : K) = (b : K)⁻¹ * s * b := by field_simp
        _ = a / s * s * b := by rw [e]
        _ = a * b := by field_simp
    have e3 : s = a * b := Subtype.ext (by simpa using e2)
    exact hs (e3 ▸ m.mul_mem_left a hb)
  subst hpm'
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k A₀ := (Subalgebra.fg_iff_finiteType A₀).1 hA₀.1
  haveI : Algebra.FiniteType k (A₀ ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  haveI : Module.Finite k (A₀ ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A₀ ⧸ m)
  haveI : Algebra.IsIntegral k (A₀ ⧸ m) := Algebra.IsIntegral.of_finite k (A₀ ⧸ m)
  intro b hb
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A₀ ⧸ m)).2
    (Ideal.Quotient.mk m ⟨b, hb⟩)
  refine ⟨c, ?_⟩
  have hmem : (⟨b, hb⟩ : A₀) - algebraMap k A₀ c ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, ← hc, Ideal.Quotient.mk_algebraMap, sub_self]
  have h1 : (1 : A₀) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 h)
  have := div_mem_nonUnits_localizationAt' hm.isPrime hmem h1
  simpa using this

def decompositionSubgroup (K : IntermediateField k E) (R : Subalgebra k E) (P : Set E) (hR : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ R, σ y ∈ R) :
    Subgroup (E ≃ₐ[K] E) where
  carrier := decompositionSet K R P
  one_mem' := fun y _ => Iff.rfl
  mul_mem' := by
    intro σ τ hσ hτ y hy
    show σ (τ y) ∈ P ↔ y ∈ P
    rw [hσ _ (hR τ y hy), hτ y hy]
  inv_mem' := by
    intro σ hσ y hy
    have h1 := hσ (σ⁻¹ y) (hR σ⁻¹ y hy)
    have h2 : σ (σ⁻¹ y) = y := by
      show (σ * σ⁻¹) y = y
      rw [mul_inv_cancel]; rfl
    rw [h2] at h1
    exact h1.symm

theorem exists_isEtaleOverAt_normal_containing_awayE_decompositionRing (hD : DecompositionRingEtaleLocally k E) (hk : IsAlgClosed k) (hk0 : CharZero k) (hE : IsAlgClosed E)
    (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    (Ω : IntermediateField K E) [FiniteDimensional K Ω] (hσΩ : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ Ω, σ y ∈ Ω)
    (A C B'' : Subalgebra k E) (hAC : A ≤ C) (hCB : C ≤ B'') (hB : Stages.IsNormalDomE B'')
    (hKfrac : ∀ y ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ y = a / b) (hBΩ : ∀ b ∈ B'', b ∈ Ω)
    (R : Subalgebra k E) (memR : ∀ y, y ∈ R ↔ IsIntegral A y ∧ y ∈ Ω)
    (hσR : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ R, σ y ∈ R)
    (P : Ideal R) (hP : P.IsPrime) (Q'' : Ideal B'') (hQ : Q''.IsPrime)
    (hBV : ∀ b ∈ B'', b ∈ Desingularization.LogRegularModels.localizationAt R P)
    (r : E) (hrB : r ∈ B'') (hrR : r ∈ R) (hrQ : r ∉ Stages.idealSet Q'')
    (hpowP : ∀ m : ℕ, r ^ m ∉ Stages.idealSet P) (hbm : ∀ b ∈ B'', ∃ m : ℕ, r ^ m * b ∈ R)
    (htrP : ∀ y ∈ R ⊓ B'', (y ∈ Stages.idealSet P ↔ y ∈ Stages.idealSet Q''))
    (hresR : ∀ y ∈ R, ∃ c : k, y - algebraMap k E c ∈ Stages.idealSet P)
    (h : E) (hhD : h ∈ decompositionRing K R (Stages.idealSet P)) (hhP : h ∉ Stages.idealSet P) (hh0 : h ≠ 0) :
    ∃ (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), Q₃.IsPrime ∧ B'' ≤ B₃ ∧
      Stages.awayE (decompositionRing K R (Stages.idealSet P)) h ≤ B₃ ∧ Stages.IsNormalDomE B₃ ∧
      Stages.idealSet Q₃ ∩ (B'' : Set E) = Stages.idealSet Q'' ∧ Stages.IsEtaleOverAt B'' B₃ (Stages.idealSet Q₃) := by
  haveI := hk
  haveI := hE
  set Dr : Subalgebra k E := decompositionRing K R (Stages.idealSet P) with hDr
  have hDrR : Dr ≤ R := fun y hy => (mem_decompositionRing_iff.1 hy).1
  let F : IntermediateField k E := InvariantIdeals.fractionFieldIn B''
  have hBF : B'' ≤ F.toSubalgebra := fun b hb => IntermediateField.subset_adjoin k _ hb
  have hFfrac : ∀ y ∈ F, y ∈ Stages.fracE B'' := fun y hy => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn y hy
    exact ⟨a, ha, b, hb, hb0, rfl⟩
  have hKF : K ≤ F := by
    intro y hy
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hKfrac y hy
    exact F.div_mem (hBF (hAC.trans hCB ha)) (hBF (hAC.trans hCB hb))
  have hFΩ : F ≤ Ω.restrictScalars k := IntermediateField.adjoin_le_iff.2 (fun b hb => hBΩ b hb)
  let Ω' : IntermediateField F E := IntermediateField.extendScalars hFΩ
  have memΩ' : ∀ y, y ∈ Ω' ↔ y ∈ Ω := fun y => Iff.rfl
  letI : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
  haveI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  have hfinΩ' : FiniteDimensional F Ω' := by
    obtain ⟨S, hS⟩ := (Module.finite_def.1 (inferInstance : Module.Finite K Ω))
    let T : Set E := Subtype.val '' (S : Set Ω)
    haveI : Finite T := Set.Finite.to_subtype (S.finite_toSet.image _)
    have hTint : ∀ t ∈ T, IsIntegral F t := fun t _ => ((hKE.isAlgebraic t).isIntegral).tower_top
    haveI := IntermediateField.finiteDimensional_adjoin hTint
    have heq : IntermediateField.adjoin F T = Ω' := by
      apply le_antisymm
      · exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
      · intro y hy
        have hyS : (⟨y, hy⟩ : Ω) ∈ Submodule.span K (S : Set Ω) := by rw [hS]; trivial
        have key : ∀ z : Ω, z ∈ Submodule.span K (S : Set Ω) → (z : E) ∈ IntermediateField.adjoin F T := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz => exact IntermediateField.subset_adjoin F T ⟨z, hz, rfl⟩
          | zero => exact (IntermediateField.adjoin F T).zero_mem
          | add z w _ _ hz hw => exact (IntermediateField.adjoin F T).add_mem hz hw
          | smul c z _ hz =>
            show (c : E) * z ∈ _
            exact (IntermediateField.adjoin F T).mul_mem
              ((IntermediateField.adjoin F T).algebraMap_mem (⟨c, hKF c.2⟩ : F)) hz
        exact key _ hyS
    rw [← heq]; infer_instance

  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := K) (L := F) (A := E)
  haveI : IsAlgClosure F E := ⟨hE, inferInstance⟩
  let toK : (E ≃ₐ[F] E) → (E ≃ₐ[K] E) := fun τ =>
    AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => τ.commutes (⟨c, hKF c.2⟩ : F))
  have htoK : ∀ τ : E ≃ₐ[F] E, ∀ y, toK τ y = τ y := fun _ _ => rfl
  have hnormΩ' : Normal F Ω' := by
    refine (IntermediateField.normal_iff_forall_map_le' (K := Ω')).2 (fun τ => ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hσΩ (toK τ) y hy

  let R' : Subalgebra k E := integralClosureInField B'' Ω'
  have memR' : ∀ y, y ∈ R' ↔ IsIntegral B'' y ∧ y ∈ Ω := fun y => Iff.rfl
  let T₁ : Subalgebra k E := R ⊔ B''
  have hT₁V : T₁ ≤ Desingularization.LogRegularModels.localizationAt R P := sup_le (InvariantIdeals.self_le_localizationAt R P) (fun b hb => hBV b hb)
  have hT₁R' : T₁ ≤ R' := sup_le
    (fun y hy => (memR' y).2 ⟨isIntegral_of_subalgebra_le (hAC.trans hCB) ((memR y).1 hy).1, ((memR y).1 hy).2⟩)
    (fun b hb => (memR' b).2 ⟨isIntegral_algebraMap (R := B'') (A := E) (x := ⟨b, hb⟩), hBΩ b hb⟩)
  let V : Subring E := (Desingularization.LogRegularModels.localizationAt R P).toSubring
  haveI : IsLocalRing V := isLocalRing_localizationAt' hP
  let jT : T₁ →+* V :=
    { toFun := fun t => ⟨t, hT₁V t.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  let 𝔭 : Ideal T₁ := (IsLocalRing.maximalIdeal V).comap jT
  have h𝔭 : 𝔭.IsPrime := Ideal.IsPrime.comap jT
  have mem𝔭 : ∀ y (hy : y ∈ T₁), (⟨y, hy⟩ : T₁) ∈ 𝔭 ↔ y ∈ nonUnits (Desingularization.LogRegularModels.localizationAt R P) := by
    intro y hy
    have hj : jT ⟨y, hy⟩ = ⟨y, hT₁V hy⟩ := rfl
    rw [Ideal.mem_comap, hj, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      exact ⟨hT₁V hy, fun hU => hnu ((isUnit_subring_mk_iff_inv_mem (hT₁V hy)).2 ⟨hU.2.1, hU.2.2⟩)⟩
    · intro hN hU
      exact hN.2 ⟨hN.1, ((isUnit_subring_mk_iff_inv_mem (hT₁V hy)).1 hU).1, ((isUnit_subring_mk_iff_inv_mem (hT₁V hy)).1 hU).2⟩
  have hone : (1 : R) ∉ P := fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)
  have nonU_R : ∀ y ∈ R, (y ∈ nonUnits (Desingularization.LogRegularModels.localizationAt R P) ↔ y ∈ Stages.idealSet P) := by
    intro y hy
    constructor
    · intro hN
      by_contra hyP
      have hyP' : (⟨y, hy⟩ : R) ∉ P := fun h1 => hyP (mem_idealSet_iff_exists_mem_ideal.2 ⟨hy, h1⟩)
      exact hN.2 ⟨hN.1, ne_zero_of_not_mem_idealSet hyP, InvariantIdeals.inv_mem_localizationAt_of_not_mem _ hyP'⟩
    · intro hyP
      have := div_mem_nonUnits_localizationAt' hP (a := ⟨y, hy⟩) (b := 1) (mem_idealSet_iff_exists_mem_ideal.1 hyP).2 hone
      simpa using this
  have nonU_B : ∀ b ∈ B'', (b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt R P) ↔ b ∈ Stages.idealSet Q'') := by
    intro b hb
    obtain ⟨m, hm⟩ := hbm b hb
    have hrm0 : r ^ m ≠ 0 := ne_zero_of_not_mem_idealSet (hpowP m)
    have hmB : r ^ m * b ∈ B'' := B''.mul_mem (B''.pow_mem hrB m) hb
    have hrmP' : (⟨r ^ m, R.pow_mem hrR m⟩ : R) ∉ P := fun h1 => hpowP m (mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h1⟩)
    have eb : b = (r ^ m * b) / r ^ m := by field_simp
    constructor
    · intro hN
      by_contra hbQ
      have hnP : r ^ m * b ∉ Stages.idealSet P := fun h1 => by
        have h2 := (htrP _ ⟨hm, hmB⟩).1 h1
        obtain ⟨_, h3⟩ := mem_idealSet_iff_exists_mem_ideal.1 h2
        rcases hQ.mem_or_mem (show (⟨r ^ m, B''.pow_mem hrB m⟩ : B'') * ⟨b, hb⟩ ∈ Q'' from h3) with h4 | h4
        · have e : (⟨r, hrB⟩ : B'') ^ m = ⟨r ^ m, B''.pow_mem hrB m⟩ := Subtype.ext (by simp)
          exact hrQ ⟨_, hQ.mem_of_pow_mem m (e ▸ h4), rfl⟩
        · exact hbQ ⟨_, h4, rfl⟩
      have hnP' : (⟨r ^ m * b, hm⟩ : R) ∉ P := fun h1 => hnP (mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h1⟩)
      have hb0 : b ≠ 0 := by rintro rfl; exact hnP (by simpa using mem_idealSet_iff_exists_mem_ideal.2 ⟨R.zero_mem, P.zero_mem⟩)
      apply hN.2
      refine ⟨hN.1, hb0, ?_⟩
      have : b⁻¹ = (r ^ m) * (r ^ m * b)⁻¹ := by field_simp
      rw [this]
      exact (Desingularization.LogRegularModels.localizationAt R P).mul_mem (InvariantIdeals.self_le_localizationAt R P (R.pow_mem hrR m))
        (InvariantIdeals.inv_mem_localizationAt_of_not_mem _ hnP')
    · intro hbQ
      have h1 : r ^ m * b ∈ Stages.idealSet P :=
        (htrP _ ⟨hm, hmB⟩).2 (mul_mem_idealSet_of_mem (B''.pow_mem hrB m) hbQ)
      have := div_mem_nonUnits_localizationAt' hP (a := ⟨_, hm⟩) (b := ⟨_, R.pow_mem hrR m⟩) (mem_idealSet_iff_exists_mem_ideal.1 h1).2 hrmP'
      rw [eb]; exact this
  obtain ⟨P', hP', hP'tr⟩ := exists_prime_over_of_integral hT₁R' (fun y hy => isIntegral_of_subalgebra_le (le_sup_right : B'' ≤ T₁) ((memR' y).1 hy).1)
    𝔭 h𝔭
  have hP'T : ∀ y ∈ T₁, (y ∈ Stages.idealSet P' ↔ y ∈ nonUnits (Desingularization.LogRegularModels.localizationAt R P)) := by
    intro y hy
    rw [← mem𝔭 y hy]
    constructor
    · intro h1
      have : y ∈ Stages.idealSet P' ∩ (T₁ : Set E) := ⟨h1, hy⟩
      rw [hP'tr] at this
      exact (mem_idealSet_iff_exists_mem_ideal.1 this).2
    · intro h1
      have : y ∈ Stages.idealSet 𝔭 ∩ (T₁ : Set E) := ⟨mem_idealSet_iff_exists_mem_ideal.2 ⟨hy, h1⟩, hy⟩
      rw [← hP'tr] at this; exact this.1.1
  have hP'R : ∀ y ∈ R, (y ∈ Stages.idealSet P' ↔ y ∈ Stages.idealSet P) := fun y hy =>
    (hP'T y ((le_sup_left : R ≤ T₁) hy)).trans (nonU_R y hy)
  have hP'B : ∀ b ∈ B'', (b ∈ Stages.idealSet P' ↔ b ∈ Stages.idealSet Q'') := fun b hb =>
    (hP'T b ((le_sup_right : B'' ≤ T₁) hb)).trans (nonU_B b hb)
  have hresB : ∀ b ∈ B'', ∃ c : k, b - algebraMap k E c ∈ Stages.idealSet P' := by
    intro b hb
    obtain ⟨a, u, hu, hbau⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 (hBV b hb)
    have hu' : (u : E) ∉ Stages.idealSet P := fun h1 => hu (mem_idealSet_iff_exists_mem_ideal.1 h1).2
    obtain ⟨ca, hca⟩ := hresR a a.2
    obtain ⟨cu, hcu⟩ := hresR u u.2
    have hcu0 : cu ≠ 0 := by
      rintro rfl
      apply hu'; simpa using hcu
    refine ⟨ca / cu, (hP'B _ (B''.sub_mem hb (B''.algebraMap_mem _))).2 ((nonU_B _ (B''.sub_mem hb
      (B''.algebraMap_mem _))).1 ?_)⟩
    have hcuE : algebraMap k E cu ≠ 0 := by simpa using hcu0
    have hu0 : (u : E) ≠ 0 := ne_zero_of_not_mem_idealSet hu'
    have hnum : (a : E) * algebraMap k E cu - algebraMap k E ca * u ∈ Stages.idealSet P := by
      have e : (a : E) * algebraMap k E cu - algebraMap k E ca * u =
          algebraMap k E cu * (a - algebraMap k E ca) - algebraMap k E ca * (u - algebraMap k E cu) := by ring
      rw [e]
      exact idealSet_sub_mem (mul_mem_idealSet_of_mem (R.algebraMap_mem cu) hca) (mul_mem_idealSet_of_mem (R.algebraMap_mem ca) hcu)
    have hden : (u : E) * algebraMap k E cu ∉ Stages.idealSet P := by
      intro h1
      obtain ⟨_, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 h1
      rcases hP.mem_or_mem (show (u : R) * algebraMap k R cu ∈ P from h2) with h3 | h3
      · exact hu h3
      · have : algebraMap k R cu * algebraMap k R cu⁻¹ ∈ P := P.mul_mem_right _ h3
        rw [← map_mul, mul_inv_cancel₀ hcu0, map_one] at this
        exact hone this
    have := div_mem_nonUnits_localizationAt' hP (a := ⟨_, coe_mem_of_mem_idealSet hnum⟩)
      (b := ⟨_, R.mul_mem u.2 (R.algebraMap_mem cu)⟩) (mem_idealSet_iff_exists_mem_ideal.1 hnum).2
      (fun h1 => hden (mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h1⟩))
    have e2 : b - algebraMap k E (ca / cu) =
        ((a : E) * algebraMap k E cu - algebraMap k E ca * u) / ((u : E) * algebraMap k E cu) := by
      rw [hbau, map_div₀]; field_simp
    rw [e2]; exact this
  obtain ⟨h', hh'D, hh'P, hEt'⟩ := hD hk hk0 hE F B'' hB hBF hFfrac Ω' hfinΩ' hnormΩ' P' hP' hresB
  set Dr' : Subalgebra k E := decompositionRing F (integralClosureInField B'' Ω') (Stages.idealSet P') with hDr'
  have hDr'R' : Dr' ≤ R' := fun y hy => (mem_decompositionRing_iff.1 hy).1
  have hBDr' : B'' ≤ Dr' := fun b hb => mem_decompositionRing_iff.2
    ⟨(memR' b).2 ⟨isIntegral_algebraMap (R := B'') (A := E) (x := ⟨b, hb⟩), hBΩ b hb⟩,
      fun τ _ => τ.commutes (⟨b, hBF hb⟩ : F)⟩
  have hDrDr' : Dr ≤ Dr' := by
    intro y hy
    refine mem_decompositionRing_iff.2 ⟨hT₁R' ((le_sup_left : R ≤ T₁) (hDrR hy)), fun τ hτ => ?_⟩
    have hτK : toK τ ∈ decompositionSet K R (Stages.idealSet P) := by
      intro z hz
      rw [← hP'R _ (hσR (toK τ) z hz), ← hP'R z hz]
      exact hτ z (hT₁R' ((le_sup_left : R ≤ T₁) hz))
    exact (mem_decompositionRing_iff.1 hy).2 (toK τ) hτK
  have hh'0 : h' ≠ 0 := ne_zero_of_not_mem_idealSet hh'P
  have hhD' : h ∈ Dr' := hDrDr' hhD
  have hhP' : h ∉ Stages.idealSet P' := fun h1 => hhP ((hP'R h (hDrR hhD)).1 h1)
  set B₃ : Subalgebra k E := Stages.awayE Dr' (h' * h) with hB₃
  have hB₃eq : B₃ = Stages.awayE (Stages.awayE Dr' h') h := Stages.awayE_mul Dr' hh'D hhD' hh'0 hh0
  have hEtB₃ : Stages.IsEtaleOver B'' B₃ := by
    rw [hB₃eq]
    exact Stages.isEtaleOver_trans hEt'
      (Stages.isEtaleOver_awayE _ h (Stages.subalgebra_le_awayE Dr' h' hhD') hh0)
  have hiceDr' : Stages.IsIntClosedInFracE Dr' := by
    rintro z ⟨a, ha, b, hb, hb0, rfl⟩ hint
    have hzB : IsIntegral B'' (a / b) :=
      isIntegral_trans_subalgebra hBDr' (fun y hy => ((memR' y).1 (hDr'R' hy)).1) hint
    refine mem_decompositionRing_iff.2 ⟨(memR' _).2 ⟨hzB, Ω.div_mem ((memR' a).1 (hDr'R' ha)).2
      ((memR' b).1 (hDr'R' hb)).2⟩, fun σ hσ => ?_⟩
    rw [map_div₀, (mem_decompositionRing_iff.1 ha).2 σ hσ, (mem_decompositionRing_iff.1 hb).2 σ hσ]
  have hhh : h' * h ∈ Dr' := Dr'.mul_mem hh'D hhD'
  have hhh0 : h' * h ≠ 0 := mul_ne_zero hh'0 hh0
  have hPD' : (P'.comap (Subalgebra.inclusion hDr'R')).IsPrime := hP'.comap _
  have hhhP : h' * h ∉ Stages.idealSet (P'.comap (Subalgebra.inclusion hDr'R')) := by
    rw [Stages.idealSet_comap_inclusion_eq_inter]
    exact fun h1 => mul_not_mem_idealSet_of_isPrime hP' (hDr'R' hh'D) (hDr'R' hhD') hh'P hhP' h1.1
  obtain ⟨Q₃, hQ₃, hQ₃tr⟩ := exists_prime_awayE_over hhh _ hPD' hhhP
  rw [Stages.idealSet_comap_inclusion_eq_inter] at hQ₃tr
  have hQ₃1 : (1 : E) ∉ Stages.idealSet Q₃ := fun h1 =>
    hQ₃.ne_top ((Ideal.eq_top_iff_one Q₃).2 (mem_idealSet_iff_exists_mem_ideal.1 h1).2)
  refine ⟨B₃, Q₃, hQ₃, hBDr'.trans (Stages.subalgebra_le_awayE Dr' _), ?_, ⟨Stages.fg_of_isEtaleOver hB.1 hEtB₃,
    Stages.isIntClosedInFracE_awayE hiceDr' hhh hhh0⟩, ?_, ⟨hEtB₃.1, 1, B₃.one_mem, hQ₃1, by rw [awayE_one]; exact hEtB₃⟩⟩
  · show Stages.awayE Dr h ≤ B₃
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => Stages.subalgebra_le_awayE Dr' _ (hDrDr' hy)) ?_)
    rintro _ rfl
    have : h⁻¹ = h' * (h' * h)⁻¹ := by field_simp
    rw [this]
    exact B₃.mul_mem (Stages.subalgebra_le_awayE Dr' _ hh'D) (Stages.inv_mem_awayE_self Dr' _)
  · ext y
    constructor
    · rintro ⟨h1, h2⟩
      have : y ∈ Stages.idealSet Q₃ ∩ (Dr' : Set E) := ⟨h1, hBDr' h2⟩
      rw [hQ₃tr] at this
      exact (hP'B y h2).1 this.1
    · intro h1
      have hyB : y ∈ B'' := by obtain ⟨z, -, rfl⟩ := h1; exact z.2
      have : y ∈ Stages.idealSet P' ∩ (Dr' : Set E) := ⟨(hP'B y hyB).2 h1, hBDr' hyB⟩
      rw [← hQ₃tr] at this
      exact ⟨this.1, hyB⟩

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion
open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Classical FieldCriterion
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem localFieldComparisonAtClosedPoint_of_decompositionRingEtaleLocally (hD : DecompositionRingEtaleLocally k E) (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K) :
    LocalFieldComparisonAtClosedPoint K X π := by
  intro hk hk0 hE hKE Y hY x hx A₀ hA₀ hsub hxA C B'' Q'' hQ hAC hCint hCB hB hEt htr
  haveI := hk
  haveI := hE
  set A : Subalgebra k E := Statement.mapToExtension K A₀ with hAdef
  have hAK : ∀ a ∈ A, a ∈ K := by rintro _ ⟨b, _, rfl⟩; exact (b : K).2

  have hresA : ∀ a ∈ A, ∃ c : k, a - algebraMap k E c ∈ Stages.idealSet Q'' := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := exists_const_sub_mem_nonUnits_of_isClosedPointIn Y x A₀ hx hA₀ hsub hxA b hb
    refine ⟨c, ?_⟩
    have := (htr (b - algebraMap k K c) (A₀.sub_mem hb (A₀.algebraMap_mem c))).2 hc
    simpa using this

  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K E := hKE
  haveI : IsSepClosure K E := ⟨inferInstance, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  haveI : IsGalois K E := inferInstance

  obtain ⟨s, hs⟩ := hB.1
  let L : IntermediateField K E := IntermediateField.adjoin K (s : Set E)
  haveI : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (hKE.isAlgebraic y).isIntegral)
  let Ω : IntermediateField K E := IntermediateField.normalClosure K L E
  have hBΩ : ∀ b ∈ B'', b ∈ Ω := by
    intro b hb
    apply IntermediateField.le_normalClosure L
    rw [← hs] at hb
    exact (Algebra.adjoin_le (show (s : Set E) ⊆ (L.restrictScalars k).toSubalgebra from
      IntermediateField.subset_adjoin K _)) hb
  have hKΩ : ∀ y ∈ K, y ∈ Ω := fun y hy => Ω.algebraMap_mem (⟨y, hy⟩ : K)
  have hσΩ : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ Ω, σ y ∈ Ω := by
    intro σ y hy
    have hn := (IntermediateField.normal_iff_forall_map_le (K := Ω)).1 inferInstance
      (σ : E →ₐ[K] E)
    exact hn ⟨y, hy, rfl⟩

  let R : Subalgebra k E := integralClosureInField A Ω
  have memR : ∀ y, y ∈ R ↔ IsIntegral A y ∧ y ∈ Ω := fun y => Iff.rfl
  have hAR : A ≤ R := fun a ha => (memR a).2 ⟨isIntegral_algebraMap (R := A) (A := E) (x := ⟨a, ha⟩), hKΩ a (hAK a ha)⟩
  have hσA : ∀ σ : E ≃ₐ[K] E, ∀ a ∈ A, σ a = a := fun σ a ha => σ.commutes (⟨a, hAK a ha⟩ : K)
  have hσR : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ R, σ y ∈ R := by
    intro σ y hy
    refine (memR _).2 ⟨?_, hσΩ σ y ((memR y).1 hy).2⟩
    let φ : E →ₐ[A] E := { σ.toRingEquiv.toRingHom with commutes' := fun a => hσA σ a a.2 }
    exact ((memR y).1 hy).1.map φ

  obtain ⟨-, g, hgB, hgQ, hEtS⟩ := hEt
  obtain ⟨Q', hQ', hQ'tr⟩ := exists_prime_awayE_over hgB Q'' hQ hgQ
  obtain ⟨r, hrS, hrQ', hrint, hrall⟩ := exists_integral_pow_mul_of_isEtaleOver hEtS Q' hQ'
  have hg0 : g ≠ 0 := by rintro rfl; exact hgQ ⟨0, Q''.zero_mem, rfl⟩
  have hrB : r ∈ B'' := by
    obtain ⟨a, ha, n, rfl⟩ := Stages.exists_eq_div_pow_of_mem_awayE B'' g hgB hrS
    exact hB.2 _ ⟨a, ha, g ^ n, B''.pow_mem hgB n, pow_ne_zero n hg0, rfl⟩ (isIntegral_of_subalgebra_le hCB hrint)
  have hrQ : r ∉ Stages.idealSet Q'' := fun h => hrQ' (by rw [← hQ'tr] at h; exact h.1)
  have hrR : r ∈ R := (memR r).2 ⟨isIntegral_trans_subalgebra hAC hCint hrint, hBΩ r hrB⟩
  have hbm : ∀ b ∈ B'', ∃ m : ℕ, r ^ m * b ∈ R := by
    intro b hb
    obtain ⟨m, hm⟩ := hrall b (Stages.subalgebra_le_awayE B'' g hb)
    exact ⟨m, (memR _).2 ⟨isIntegral_trans_subalgebra hAC hCint hm, hBΩ _ (B''.mul_mem (B''.pow_mem hrB m) hb)⟩⟩

  let C' : Subalgebra k E := R ⊓ B''
  have hC'R : C' ≤ R := inf_le_left
  have hC'B : C' ≤ B'' := inf_le_right
  have hAC' : A ≤ C' := le_inf hAR (hAC.trans hCB)
  obtain ⟨P, hP, hPtr⟩ := exists_prime_over_of_integral hC'R (fun y hy => isIntegral_of_subalgebra_le hAC' ((memR y).1 hy).1)
    (Q''.comap (Subalgebra.inclusion hC'B)) (hQ.comap _)
  rw [Stages.idealSet_comap_inclusion_eq_inter] at hPtr
  have htrP : ∀ y ∈ C', (y ∈ Stages.idealSet P ↔ y ∈ Stages.idealSet Q'') := by
    intro y hy
    constructor
    · intro h; have : y ∈ Stages.idealSet P ∩ (C' : Set E) := ⟨h, hy⟩; rw [hPtr] at this; exact this.1
    · intro h; have : y ∈ Stages.idealSet Q'' ∩ (C' : Set E) := ⟨h, hy⟩; rw [← hPtr] at this; exact this.1
  have hresAP : ∀ a ∈ A, ∃ c : k, a - algebraMap k E c ∈ Stages.idealSet P := by
    intro a ha
    obtain ⟨c, hc⟩ := hresA a ha
    exact ⟨c, (htrP _ (C'.sub_mem (hAC' ha) (C'.algebraMap_mem c))).2 hc⟩
  have hresR : ∀ y ∈ R, ∃ c : k, y - algebraMap k E c ∈ Stages.idealSet P :=
    fun y hy => exists_const_sub_mem_idealSet_of_isIntegral hAR hP hresAP hy ((memR y).1 hy).1

  have hrP : r ∉ Stages.idealSet P := fun h => hrQ ((htrP r ⟨hrR, hrB⟩).1 h)
  have hpowP : ∀ m : ℕ, r ^ m ∉ Stages.idealSet P := by
    intro m
    induction m with
    | zero => intro h; rw [pow_zero] at h; exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (by
        obtain ⟨_, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 h; exact h2))
    | succ n ih => rw [pow_succ]; exact mul_not_mem_idealSet_of_isPrime hP (R.pow_mem hrR n) hrR ih hrP
  have hBV : ∀ b ∈ B'', b ∈ Desingularization.LogRegularModels.localizationAt R P := by
    intro b hb
    obtain ⟨m, hm⟩ := hbm b hb
    refine (InvariantIdeals.mem_localizationAt_iff_div hP).2 ⟨⟨_, hm⟩, ⟨_, R.pow_mem hrR m⟩, fun h => hpowP m (mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h⟩), ?_⟩
    have : r ^ m ≠ 0 := ne_zero_of_not_mem_idealSet (hpowP m)
    field_simp
  have hgV : g⁻¹ ∈ Desingularization.LogRegularModels.localizationAt R P := by
    obtain ⟨m, hm⟩ := hbm g hgB
    have hnP : r ^ m * g ∉ Stages.idealSet P := by
      intro h
      have h' := (htrP _ ⟨hm, B''.mul_mem (B''.pow_mem hrB m) hgB⟩).1 h
      obtain ⟨_, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 h'
      rcases hQ.mem_or_mem (show (⟨r ^ m, B''.pow_mem hrB m⟩ : B'') * ⟨g, hgB⟩ ∈ Q'' from h2) with h3 | h3
      · have e : (⟨r, hrB⟩ : B'') ^ m = ⟨r ^ m, B''.pow_mem hrB m⟩ := Subtype.ext (by simp)
        exact hrQ ⟨_, hQ.mem_of_pow_mem m (e ▸ h3), rfl⟩
      · exact hgQ ⟨_, h3, rfl⟩
    refine (InvariantIdeals.mem_localizationAt_iff_div hP).2 ⟨⟨_, R.pow_mem hrR m⟩, ⟨_, hm⟩, fun h => hnP (mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h⟩), ?_⟩
    have : r ^ m ≠ 0 := ne_zero_of_not_mem_idealSet (hpowP m)
    field_simp
  have hSV : Stages.awayE B'' g ≤ Desingularization.LogRegularModels.localizationAt R P :=
    Algebra.adjoin_le (Set.union_subset (fun b hb => hBV b hb) (by
      rintro _ rfl; exact hgV))

  have hAnorm : Stages.IsNormalDomE A :=
    isNormalDomE_of_fg_isIntegrallyClosed A (hA₀.1.map K.val) (LocalGoodness.isIntegrallyClosed_toE hA₀)
  have hKfrac : ∀ y ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ y = a / b := by
    intro y hy
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hA₀.2.1 ⟨y, hy⟩
    refine ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, fun h => hb0 (Subtype.ext h), ?_⟩
    have := congrArg Subtype.val e
    simpa using this
  obtain ⟨h, hhD, hhP, hEtN⟩ := hD hk hk0 hE K A hAnorm (fun a ha => hAK a ha) (fun y hy => hKfrac y hy) Ω
    inferInstance inferInstance P hP hresAP
  set Dr : Subalgebra k E := decompositionRing K (integralClosureInField A Ω) (Stages.idealSet P) with hDr
  set NA : Subalgebra k E := Stages.awayE Dr h with hNA
  have hDrR : Dr ≤ R := fun y hy => (mem_decompositionRing_iff.1 hy).1
  have hADr : A ≤ Dr := fun a ha => mem_decompositionRing_iff.2 ⟨hAR ha, fun σ _ => hσA σ a ha⟩
  have hh0 : h ≠ 0 := ne_zero_of_not_mem_idealSet hhP

  have hDrΩ : ∀ y ∈ Dr, y ∈ Ω := fun y hy => ((memR y).1 (hDrR hy)).2
  have hiceDr : Stages.IsIntClosedInFracE Dr := by
    rintro z ⟨a, ha, b, hb, hb0, rfl⟩ hint
    have hzA : IsIntegral A (a / b) :=
      isIntegral_trans_subalgebra hADr (fun y hy => ((memR y).1 (hDrR hy)).1) hint
    refine mem_decompositionRing_iff.2 ⟨(memR _).2 ⟨hzA, Ω.div_mem (hDrΩ a ha) (hDrΩ b hb)⟩, fun σ hσ => ?_⟩
    rw [map_div₀, (mem_decompositionRing_iff.1 ha).2 σ hσ, (mem_decompositionRing_iff.1 hb).2 σ hσ]
  have hNAnorm : Stages.IsNormalDomE NA :=
    ⟨Stages.fg_of_isEtaleOver hAnorm.1 hEtN, Stages.isIntClosedInFracE_awayE hiceDr hhD hh0⟩

  let N : InvariantIdeals.EtaleNeighborhood K Y :=
    { piece := A₀, etaleRing := NA, isChart_piece := hA₀, spec_piece_subset := hsub, piece_le_etaleRing := hEtN.1, etale := hEtN.2,
      isIntegrallyClosed := Stages.isIntegrallyClosed_of_isNormalDomE NA hNAnorm }
  have hPD : (P.comap (Subalgebra.inclusion hDrR)).IsPrime := hP.comap _
  have hhPD : h ∉ Stages.idealSet (P.comap (Subalgebra.inclusion hDrR)) := by
    rw [Stages.idealSet_comap_inclusion_eq_inter]; exact fun hx => hhP hx.1
  obtain ⟨q, hq, hqtr⟩ := exists_prime_awayE_over hhD _ hPD hhPD
  rw [Stages.idealSet_comap_inclusion_eq_inter] at hqtr
  have hNlies : N.LiesOver x := by
    refine ⟨hxA, q, hq, fun b hb => ?_⟩
    have hbA : ((b : K) : E) ∈ A := ⟨b, hb, rfl⟩
    have hbD : ((b : K) : E) ∈ Dr := hADr hbA
    rw [← htr b hb, ← htrP _ (hAC' hbA)]
    constructor
    · intro h1
      have : ((b : K) : E) ∈ Stages.idealSet q ∩ (Dr : Set E) := ⟨mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h1⟩, hbD⟩
      rw [hqtr] at this; exact this.1
    · intro h1
      have : ((b : K) : E) ∈ Stages.idealSet P ∩ (Dr : Set E) := ⟨h1, hbD⟩
      rw [← hqtr] at this
      obtain ⟨_, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 this.1
      exact h2
  refine ⟨N, hNlies, ?_, ?_⟩
  ·
    have hKC : ∀ y ∈ K, y ∈ InvariantIdeals.fractionFieldIn C := by
      intro y hy
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hKfrac y hy
      exact (InvariantIdeals.fractionFieldIn C).div_mem (IntermediateField.subset_adjoin k _ (hAC ha))
        (IntermediateField.subset_adjoin k _ (hAC hb))
    let M₁ : IntermediateField k E := InvariantIdeals.fractionFieldIn NA ⊔ InvariantIdeals.fractionFieldIn C
    have hKM : K ≤ M₁ := fun y hy => (le_sup_right : InvariantIdeals.fractionFieldIn C ≤ M₁) (hKC y hy)
    let M₁K : IntermediateField K E := IntermediateField.extendScalars hKM
    let Dg : Subgroup (E ≃ₐ[K] E) := decompositionSubgroup K R (Stages.idealSet P) hσR
    have hΩD : Ω.fixingSubgroup ≤ Dg := by
      intro σ hσ y hy
      have : σ y = y := (IntermediateField.mem_fixingSubgroup_iff Ω σ).1 hσ y ((memR y).1 hy).2
      rw [this]
    have hDopen : IsOpen (Dg : Set (E ≃ₐ[K] E)) :=
      Subgroup.isOpen_mono hΩD (IntermediateField.fixingSubgroup_isOpen Ω)
    have hDclosed : IsClosed (Dg : Set (E ≃ₐ[K] E)) := Subgroup.isClosed_of_isOpen Dg hDopen
    have hfix : (IntermediateField.fixedField Dg).fixingSubgroup = Dg :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨Dg, hDclosed⟩
    have hFD : ∀ y ∈ IntermediateField.fixedField Dg, y ∈ InvariantIdeals.fractionFieldIn NA := by
      intro y hy
      have hyΩ : y ∈ Ω := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup Ω]
        exact (IntermediateField.mem_fixedField_iff _ _).2 (fun σ hσ =>
          ((IntermediateField.mem_fixedField_iff _ _).1 hy) σ (hΩD hσ))
      obtain ⟨d, hdA, hd0, hdint⟩ := KummerCharts.exists_isIntegral_mul_of_isAlgebraic K A hAK hKfrac (hKE.isAlgebraic y)
      have hdyD : d * y ∈ Dr := by
        refine mem_decompositionRing_iff.2 ⟨(memR _).2 ⟨hdint, Ω.mul_mem (hKΩ d (hAK d hdA)) hyΩ⟩, fun σ hσ => ?_⟩
        rw [map_mul, hσA σ d hdA, ((IntermediateField.mem_fixedField_iff _ _).1 hy) σ hσ]
      have e : y = (d * y) / d := by field_simp
      rw [e]
      exact (InvariantIdeals.fractionFieldIn NA).div_mem
        (IntermediateField.subset_adjoin k _ (Stages.subalgebra_le_awayE Dr h hdyD))
        (IntermediateField.subset_adjoin k _ (Stages.subalgebra_le_awayE Dr h (hADr hdA)))
    have key : ∀ b ∈ B'', b ∈ M₁ := by
      intro b hb
      have : b ∈ M₁K := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup M₁K]
        refine (IntermediateField.mem_fixedField_iff _ _).2 (fun σ hσ => ?_)
        have hσM : ∀ y ∈ M₁, σ y = y := fun y hy => (IntermediateField.mem_fixingSubgroup_iff M₁K σ).1 hσ y hy
        have hσD : σ ∈ Dg := by
          rw [← hfix]
          exact (IntermediateField.mem_fixingSubgroup_iff _ σ).2
            (fun y hy => hσM y ((le_sup_left : InvariantIdeals.fractionFieldIn NA ≤ M₁) (hFD y hy)))
        exact eq_self_on_isEtaleOver_of_decomposition hEtS P hP hresR σ (hσR σ) hσD
          (fun c hc => hσM c ((le_sup_right : InvariantIdeals.fractionFieldIn C ≤ M₁) (IntermediateField.subset_adjoin k _ hc)))
          hSV b (Stages.subalgebra_le_awayE B'' g hb)
      exact this
    exact IntermediateField.adjoin_le_iff.2 key
  · exact exists_isEtaleOverAt_normal_containing_awayE_decompositionRing hD hk hk0 hE K hKE Ω hσΩ A C B'' hAC hCB hB hKfrac hBΩ R memR hσR P hP Q'' hQ hBV r hrB hrR hrQ
      hpowP hbm htrP hresR h hhD hhP hh0

end Foliation.AllRanks.Global.FieldCriterion
