import Foliation.AllRanks.Global.Stages.LocalizedPresentationNode

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

section galpha

variable {A₂ : Type v} [CommRing A₂] {ρ : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)
  {S : Type v} [CommRing S] [Algebra A₂ S] {T : Type u} [CommRing T] (κ : S →+* T)

def lastVarToPolynomialAway {m : ℕ} (s : MvPolynomial (Fin m) A₂) :
    MvPolynomial (Fin (m + 1)) A₂ →+* Polynomial (Localization.Away s) :=
  eval₂Hom ((Polynomial.C).comp (algebraMap A₂ (Localization.Away s)))
    (Fin.lastCases (motive := fun _ => Polynomial (Localization.Away s)) Polynomial.X
      (fun j => Polynomial.C (algebraMap _ (Localization.Away s) (X j : MvPolynomial (Fin m) A₂))))

theorem algebraMap_away_eq_algebraMap_C {m : ℕ} (s : MvPolynomial (Fin m) A₂) (a : A₂) :
    algebraMap A₂ (Localization.Away s) a = algebraMap _ (Localization.Away s) (C a : MvPolynomial (Fin m) A₂) := by
  rw [IsScalarTower.algebraMap_apply A₂ (MvPolynomial (Fin m) A₂) (Localization.Away s)]
  rfl

theorem lastVarToPolynomialAway_C {m : ℕ} (s : MvPolynomial (Fin m) A₂) (a : A₂) :
    lastVarToPolynomialAway s (C a) = Polynomial.C (algebraMap _ (Localization.Away s) (C a : MvPolynomial (Fin m) A₂)) := by
  simp only [lastVarToPolynomialAway, eval₂Hom_C, RingHom.comp_apply, algebraMap_away_eq_algebraMap_C]

theorem lastVarToPolynomialAway_X_last {m : ℕ} (s : MvPolynomial (Fin m) A₂) : lastVarToPolynomialAway s (X (Fin.last m)) = Polynomial.X := by
  simp [lastVarToPolynomialAway]

theorem lastVarToPolynomialAway_X_castSucc {m : ℕ} (s : MvPolynomial (Fin m) A₂) (j : Fin m) :
    lastVarToPolynomialAway s (X j.castSucc) = Polynomial.C (algebraMap _ (Localization.Away s) (X j : MvPolynomial (Fin m) A₂)) := by
  simp [lastVarToPolynomialAway]

set_option maxHeartbeats 900000 in
theorem lastVarToPolynomialAway_rename_castSucc {m : ℕ} (s : MvPolynomial (Fin m) A₂) (p : MvPolynomial (Fin m) A₂) :
    lastVarToPolynomialAway s (rename Fin.castSucc p) = Polynomial.C (algebraMap _ (Localization.Away s) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, lastVarToPolynomialAway_C]
  | add p q hp hq => rw [map_add, RingHom.map_add, hp, hq, RingHom.map_add, RingHom.map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, rename_X, lastVarToPolynomialAway_X_castSucc, map_mul, map_mul]

theorem localizedPresentationDatum_D_eq_extendDerivationFormallyEtale {m : ℕ} {s : MvPolynomial (Fin m) A₂} (R : Ideal (Localization.Away s)) (i : Fin (ρ + m)) :
    (localizedPresentationDatum δ₂ cT₂ m R).derivation i = extendDerivationFormallyEtale (canonicalPresentationAction δ₂ i) := rfl

variable {δ₂ cT₂}

theorem polynomialDatum_localizedPresentationDatum_D_lastVarToPolynomialAway {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (G : Localization.Away s) (k : Fin (ρ + m + 1)) (p : MvPolynomial (Fin (m + 1)) A₂) :
    (polynomialDatum (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G).derivation k (lastVarToPolynomialAway s p) =
      lastVarToPolynomialAway s (canonicalPresentationAction δ₂ (Fin.cast (Nat.add_assoc ρ m 1) k) p) := by
  have hD := isPresentationAction_canonicalPresentationAction (n := m + 1) δ₂
  have hD0 := isPresentationAction_canonicalPresentationAction (n := m) δ₂
  have hl : ∀ q, (polynomialDatum (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G).derivation (Fin.last (ρ + m)) q =
      Polynomial.derivative q := fun q => polynomialDatum_derivation_last (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G q
  have hcs : ∀ (k' : Fin (ρ + m)) q, (polynomialDatum (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G).derivation
      k'.castSucc q = derivationCoeffwise (extendDerivationFormallyEtale (T := Localization.Away s) (canonicalPresentationAction δ₂ k')) q := by
    intro k' q
    rw [polynomialDatum_derivation_castSucc (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G k' q, localizedPresentationDatum_D_eq_extendDerivationFormallyEtale]
  refine derivation_mvPolynomial_ext_along (lastVarToPolynomialAway s) _ _ (fun a => ?_) (fun j => ?_) p
  · induction k using Fin.lastCases with
    | last =>
      have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.last (ρ + m)) = Fin.natAdd ρ (Fin.last m) :=
        Fin.ext (by simp)
      rw [hl, hidx, hD.2.2.1, lastVarToPolynomialAway_C, Polynomial.derivative_C, map_zero]
    | cast k' =>
      rw [hcs, lastVarToPolynomialAway_C, derivationCoeffwise_constant]
      show Polynomial.C (extendDerivationFormallyEtale (T := Localization.Away s) (canonicalPresentationAction δ₂ k') (algebraMap _ _ (C a))) = _
      rw [extendDerivationFormallyEtale_algebraMap]
      induction k' using Fin.addCases with
      | left a' =>
        have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.castAdd m a').castSucc = Fin.castAdd (m + 1) a' :=
          Fin.ext rfl
        rw [hidx, hD.1, hD0.1, lastVarToPolynomialAway_C]
      | right j'' =>
        have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.natAdd ρ j'').castSucc = Fin.natAdd ρ j''.castSucc :=
          Fin.ext rfl
        rw [hidx, hD.2.2.1, hD0.2.2.1, map_zero, map_zero, map_zero]
  · induction k using Fin.lastCases with
    | last =>
      have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.last (ρ + m)) = Fin.natAdd ρ (Fin.last m) :=
        Fin.ext (by simp)
      rw [hl, hidx, hD.2.2.2]
      induction j using Fin.lastCases with
      | last => rw [lastVarToPolynomialAway_X_last, Polynomial.derivative_X, if_pos rfl, map_one]
      | cast j' =>
        rw [lastVarToPolynomialAway_X_castSucc, Polynomial.derivative_C, if_neg (Fin.castSucc_ne_last j').symm, map_zero]
    | cast k' =>
      rw [hcs]
      induction j using Fin.lastCases with
      | last =>
        rw [lastVarToPolynomialAway_X_last, derivationCoeffwise_X]
        induction k' using Fin.addCases with
        | left a' =>
          have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.castAdd m a').castSucc = Fin.castAdd (m + 1) a' :=
            Fin.ext rfl
          rw [hidx, hD.2.1, map_zero]
        | right j'' =>
          have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.natAdd ρ j'').castSucc = Fin.natAdd ρ j''.castSucc :=
            Fin.ext rfl
          rw [hidx, hD.2.2.2, if_neg (Fin.castSucc_ne_last j''), map_zero]
      | cast j' =>
        rw [lastVarToPolynomialAway_X_castSucc, derivationCoeffwise_constant]
        show Polynomial.C (extendDerivationFormallyEtale (T := Localization.Away s) (canonicalPresentationAction δ₂ k') (algebraMap _ _ (X j'))) = _
        rw [extendDerivationFormallyEtale_algebraMap]
        induction k' using Fin.addCases with
        | left a' =>
          have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.castAdd m a').castSucc = Fin.castAdd (m + 1) a' :=
            Fin.ext rfl
          rw [hidx, hD.2.1, hD0.2.1, map_zero, map_zero, map_zero]
        | right j'' =>
          have hidx : Fin.cast (Nat.add_assoc ρ m 1) (Fin.natAdd ρ j'').castSucc = Fin.natAdd ρ j''.castSucc :=
            Fin.ext rfl
          rw [hidx, hD.2.2.2, hD0.2.2.2]
          by_cases hj : j'' = j'
          · subst hj; simp
          · have hj' : j''.castSucc ≠ j'.castSucc := fun h => hj (Fin.castSucc_injective _ h)
            rw [if_neg hj, if_neg hj', map_zero, map_zero, map_zero]

end galpha

section galpha2

variable {A₂ : Type v} [CommRing A₂] {ρ : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)
  {S : Type v} [CommRing S] [Algebra A₂ S] {T : Type u} [CommRing T] (κ : S →+* T)

def localizedPresentationPolynomialPointedDatum {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (G : Localization.Away s) : PointedDatum.{u, v} T :=
  ⟨Polynomial (Localization.Away s), polynomialDatum (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G, m + 1,
    (κ.comp (localizedPresentationEval v s hu)).comp (Polynomial.evalRingHom G)⟩

theorem localizedPresentationEval_congr {m : ℕ} {v v' : Fin m → S} (hv : v = v') (s : MvPolynomial (Fin m) A₂)
    (hu : IsUnit (aeval v s)) (hu' : IsUnit (aeval v' s)) : localizedPresentationEval v s hu = localizedPresentationEval v' s hu' := by
  subst hv; rfl

def localizedPresentationRename {m m' : ℕ} (f : Fin m → Fin m') (s : MvPolynomial (Fin m) A₂) :
    Localization.Away s →+* Localization.Away (rename f s) :=
  IsLocalization.Away.lift s (g := (algebraMap (MvPolynomial (Fin m') A₂) (Localization.Away (rename f s))).comp
    (rename f).toRingHom) (IsLocalization.Away.algebraMap_isUnit (rename f s))

theorem localizedPresentationRename_algebraMap {m m' : ℕ} (f : Fin m → Fin m') (s : MvPolynomial (Fin m) A₂) (p : MvPolynomial (Fin m) A₂) :
    localizedPresentationRename f s (algebraMap _ _ p) = algebraMap (MvPolynomial (Fin m') A₂) (Localization.Away (rename f s)) (rename f p) :=
  IsLocalization.Away.lift_eq _ _ _

theorem localizedPresentationEval_comp_localizedPresentationRename {m m' : ℕ} (f : Fin m → Fin m') (v' : Fin m' → S) (s : MvPolynomial (Fin m) A₂)
    (hu' : IsUnit (aeval v' (rename f s))) (hu : IsUnit (aeval (v' ∘ f) s)) :
    (localizedPresentationEval v' (rename f s) hu').comp (localizedPresentationRename f s) = localizedPresentationEval (v' ∘ f) s hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, localizedPresentationRename_algebraMap, localizedPresentationEval_algebraMap, rename_C, aeval_C]
  · intro j
    simp only [RingHom.comp_apply, localizedPresentationRename_algebraMap, localizedPresentationEval_algebraMap, rename_X, aeval_X, Function.comp_apply]

variable {δ₂ cT₂}

theorem isRestrictionMove_localizedPresentationPolynomialPointedDatum {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (G : Localization.Away s) :
    IsRestrictionMove (localizedPresentationPolynomialPointedDatum δ₂ cT₂ κ v s hu G) (localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu) :=
  ⟨Polynomial.X - Polynomial.C G, Pi.single (Fin.last (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))).rank) 1,
    Polynomial.evalRingHom G, polynomialDatumRestrict _ G, polynomialDatum_isRestriction _ G, rfl, rfl⟩

theorem localizedPresentationPolynomialPointedDatum_ok (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
    {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (G : Localization.Away s) : (localizedPresentationPolynomialPointedDatum δ₂ cT₂ κ v s hu G).IsDatumWithIdealInKer := by
  refine ⟨polynomialDatum_isLieDatum _ G (localizedPresentationPointedDatum_ok κ hN hrat hbrk v s hu).1, ?_⟩
  show (RingHom.ker (localizedPresentationEval v s hu)).map Polynomial.C ⊔ Ideal.span {Polynomial.X - Polynomial.C G} ≤
    RingHom.ker ((κ.comp (localizedPresentationEval v s hu)).comp (Polynomial.evalRingHom G))
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    show κ (localizedPresentationEval v s hu ((Polynomial.C x).eval G)) = 0
    rw [Polynomial.eval_C, RingHom.mem_ker.mp hx, map_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp

set_option maxHeartbeats 1000000 in
theorem isBaseChangeMove_snoc_localizedPresentationPolynomialPointedDatum {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (G : Localization.Away s) (w : S) (hw : localizedPresentationEval v s hu G = w)
    (hu1 : IsUnit (aeval (Fin.snoc v w : Fin (m + 1) → S) (rename Fin.castSucc s))) :
    IsBaseChangeMove (localizedPresentationPointedDatum δ₂ cT₂ κ (m + 1) (Fin.snoc v w) (rename Fin.castSucc s) hu1)
      (localizedPresentationPolynomialPointedDatum δ₂ cT₂ κ v s hu G) := by
  have hs1 : IsUnit (lastVarToPolynomialAway s (rename Fin.castSucc s)) := by
    rw [lastVarToPolynomialAway_rename_castSucc]; exact (IsLocalization.Away.algebraMap_isUnit s).map _
  let σ : Localization.Away (rename Fin.castSucc s) →+* Polynomial (Localization.Away s) :=
    IsLocalization.Away.lift (rename Fin.castSucc s) (g := lastVarToPolynomialAway s) hs1
  have hσ : ∀ p, σ (algebraMap _ _ p) = lastVarToPolynomialAway s p := fun p => IsLocalization.Away.lift_eq _ _ _
  have hχσ : (Polynomial.eval₂RingHom (localizedPresentationEval v s hu) (localizedPresentationEval v s hu G)).comp σ =
      localizedPresentationEval (Fin.snoc v w : Fin (m + 1) → S) (rename Fin.castSucc s) hu1 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (rename Fin.castSucc s))
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, hσ, lastVarToPolynomialAway_C, localizedPresentationEval_algebraMap, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, aeval_C]
    · intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [RingHom.comp_apply, hσ, lastVarToPolynomialAway_X_last, localizedPresentationEval_algebraMap, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, aeval_X, Fin.snoc_last, hw]
      | cast j =>
        simp only [RingHom.comp_apply, hσ, lastVarToPolynomialAway_X_castSucc, localizedPresentationEval_algebraMap, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, aeval_X, Fin.snoc_castSucc]
  have hsnoc : (Fin.snoc v w : Fin (m + 1) → S) ∘ Fin.castSucc = v :=
    _root_.funext fun j => Fin.snoc_castSucc (α := fun _ => S) _ _ _
  have hu0 : IsUnit (aeval ((Fin.snoc v w : Fin (m + 1) → S) ∘ Fin.castSucc) s) := by rw [hsnoc]; exact hu
  have hiota : (localizedPresentationEval (Fin.snoc v w : Fin (m + 1) → S) (rename Fin.castSucc s) hu1).comp
      (localizedPresentationRename Fin.castSucc s) = localizedPresentationEval v s hu := by
    rw [localizedPresentationEval_comp_localizedPresentationRename Fin.castSucc _ s hu1 hu0, localizedPresentationEval_congr hsnoc s hu0 hu]
  have hσι : σ.comp (localizedPresentationRename Fin.castSucc s) = Polynomial.C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    refine RingHom.ext (fun p => ?_)
    simp only [RingHom.comp_apply, localizedPresentationRename_algebraMap, hσ, lastVarToPolynomialAway_rename_castSucc]
  have hπ : ((κ.comp (localizedPresentationEval v s hu)).comp (Polynomial.evalRingHom G)).comp σ =
      κ.comp (localizedPresentationEval (Fin.snoc v w : Fin (m + 1) → S) (rename Fin.castSucc s) hu1) := by
    rw [← hχσ]
    refine RingHom.ext (fun x => ?_)
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_at_apply]
  refine ⟨σ, rfl, 1, by simp, ?_, ?_, hπ, rfl⟩
  · intro i f
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine derivation_comp_eq_of_eq_on_base_localization (Submonoid.powers (rename Fin.castSucc s)) σ _ _ (fun p => ?_) f
    show (polynomialDatum (localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu))) G).derivation _
        (σ (algebraMap (MvPolynomial (Fin (m + 1)) A₂) (Localization.Away (rename Fin.castSucc s)) p)) =
      σ (extendDerivationFormallyEtale (T := Localization.Away (rename Fin.castSucc s)) (canonicalPresentationAction δ₂ i)
        (algebraMap (MvPolynomial (Fin (m + 1)) A₂) (Localization.Away (rename Fin.castSucc s)) p))
    rw [extendDerivationFormallyEtale_algebraMap, hσ, hσ, polynomialDatum_localizedPresentationDatum_D_lastVarToPolynomialAway]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  · show (RingHom.ker (localizedPresentationEval v s hu)).map Polynomial.C ⊔ Ideal.span {Polynomial.X - Polynomial.C G} =
      (RingHom.ker (localizedPresentationEval (Fin.snoc v w : Fin (m + 1) → S) (rename Fin.castSucc s) hu1)).map σ
    rw [← ker_polynomial_eval₂RingHom]
    apply le_antisymm
    · rw [ker_polynomial_eval₂RingHom]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        have e : Polynomial.C r = σ (localizedPresentationRename Fin.castSucc s r) := by rw [← RingHom.comp_apply, hσι]
        rw [Ideal.mem_comap, e]
        apply Ideal.mem_map_of_mem
        rw [RingHom.mem_ker, ← RingHom.comp_apply, hiota]
        exact hr
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        have e : Polynomial.X - Polynomial.C G =
            σ (algebraMap (MvPolynomial (Fin (m + 1)) A₂) (Localization.Away (rename Fin.castSucc s))
              (X (Fin.last m)) - localizedPresentationRename Fin.castSucc s G) := by
          rw [RingHom.map_sub, hσ, lastVarToPolynomialAway_X_last, ← RingHom.comp_apply σ, hσι]
        rw [SetLike.mem_coe, e]
        apply Ideal.mem_map_of_mem
        rw [RingHom.mem_ker, RingHom.map_sub, localizedPresentationEval_algebraMap, aeval_X, Fin.snoc_last, ← RingHom.comp_apply, hiota, hw,
          sub_self]
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hχσ]
      exact hx

theorem zigzag_localizedPresentationPointedDatum_snoc (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
    {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (G : Localization.Away s) (w : S) (hw : localizedPresentationEval v s hu G = w)
    (hu1 : IsUnit (aeval (Fin.snoc v w : Fin (m + 1) → S) (rename Fin.castSucc s))) :
    MoveZigzag (localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu) (localizedPresentationPointedDatum δ₂ cT₂ κ (m + 1) (Fin.snoc v w) (rename Fin.castSucc s) hu1) :=
  MoveZigzag.head (localizedPresentationPointedDatum_ok κ hN hrat hbrk v s hu) (Or.inr (Or.inr (Or.inr (isRestrictionMove_localizedPresentationPolynomialPointedDatum κ v s hu G))))
    (zigzag_of_isMove (localizedPresentationPolynomialPointedDatum_ok κ hN hrat hbrk v s hu G) (localizedPresentationPointedDatum_ok κ hN hrat hbrk _ _ hu1)
      (Or.inr (Or.inl (isBaseChangeMove_snoc_localizedPresentationPolynomialPointedDatum κ v s hu G w hw hu1))))

theorem zigzag_localizedPresentationPointedDatum_append (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
    {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (hsurj : Function.Surjective (localizedPresentationEval v s hu)) :
    ∀ (k : ℕ) (w : Fin k → S) (huk : IsUnit (aeval (Fin.append v w) (rename (Fin.castAdd k) s))),
      MoveZigzag (localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu)
        (localizedPresentationPointedDatum δ₂ cT₂ κ (m + k) (Fin.append v w) (rename (Fin.castAdd k) s) huk) := by
  have hcomp : ∀ (k : ℕ) (w : Fin k → S), Fin.append v w ∘ Fin.castAdd k = v :=
    fun k w => _root_.funext fun i => Fin.append_left v w i
  intro k
  induction k with
  | zero =>
    intro w huk
    have e1 : Fin.append v w = v := by
      funext i
      have := Fin.append_left v w i
      simpa using this
    have e2 : rename (Fin.castAdd 0 : Fin m → Fin (m + 0)) s = s := by
      have : (Fin.castAdd 0 : Fin m → Fin (m + 0)) = id := _root_.funext fun i => Fin.ext rfl
      rw [this]; exact rename_id_apply s
    rw [localizedPresentationPointedDatum_congr δ₂ cT₂ κ e1 e2 huk hu]
    exact MoveZigzag.refl _ (localizedPresentationPointedDatum_ok κ hN hrat hbrk v s hu)
  | succ k ih =>
    intro w huk
    have hu' : IsUnit (aeval (Fin.append v (Fin.init w)) (rename (Fin.castAdd k) s)) := by
      rw [aeval_rename, hcomp]; exact hu
    have Z1 := ih (Fin.init w) hu'
    have hu0 : IsUnit (aeval (Fin.append v (Fin.init w) ∘ Fin.castAdd k) s) := by rw [hcomp]; exact hu
    have hsurj' : Function.Surjective (localizedPresentationEval (Fin.append v (Fin.init w)) (rename (Fin.castAdd k) s) hu') := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨localizedPresentationRename (Fin.castAdd k) s x, ?_⟩
      rw [← RingHom.comp_apply, localizedPresentationEval_comp_localizedPresentationRename (Fin.castAdd k) _ s hu' hu0, localizedPresentationEval_congr (hcomp k _) s hu0 hu, hx]
    obtain ⟨G, hG⟩ := hsurj' (w (Fin.last k))
    have hsn : (Fin.snoc (Fin.append v (Fin.init w)) (w (Fin.last k)) : Fin (m + k + 1) → S) ∘ Fin.castSucc =
        Fin.append v (Fin.init w) := _root_.funext fun j => Fin.snoc_castSucc (α := fun _ => S) _ _ _
    have hu1 : IsUnit (aeval (Fin.snoc (Fin.append v (Fin.init w)) (w (Fin.last k)) : Fin (m + k + 1) → S)
        (rename Fin.castSucc (rename (Fin.castAdd k) s))) := by
      rw [aeval_rename, hsn]; exact hu'
    have Z2 := zigzag_localizedPresentationPointedDatum_snoc κ hN hrat hbrk (Fin.append v (Fin.init w)) _ hu' G (w (Fin.last k)) hG hu1
    have ev : (Fin.snoc (Fin.append v (Fin.init w)) (w (Fin.last k)) : Fin (m + k + 1) → S) =
        Fin.append v w := by
      rw [← Fin.append_snoc, Fin.snoc_init_self]
    have es : rename Fin.castSucc (rename (Fin.castAdd k) s) = rename (Fin.castAdd (k + 1)) s := by
      rw [rename_rename]
      congr 1
    rw [localizedPresentationPointedDatum_congr δ₂ cT₂ κ ev es hu1 huk] at Z2
    exact zigzag_trans Z1 Z2

end galpha2

end Foliation.AllRanks.Global.Stages

end
