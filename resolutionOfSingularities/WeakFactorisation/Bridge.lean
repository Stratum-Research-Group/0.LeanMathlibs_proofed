import Desingularization.WeakFactorization.FactorizationWithBoundary
import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Blowup.BlowupProper
import WeakFactorisation.Statements
import Desingularization.HironakaResolution.Blowup.BlowupCoproductSupplement
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace WeakFactorisation.Bridge

open WeakFactorisation TopologicalSpace

private theorem spanFinrank_maximalIdeal_quotient_add_one_le {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2)
    (hx : x ∈ IsLocalRing.maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] :
    (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
  classical
  set f := Ideal.Quotient.mk (Ideal.span {x}) with hf
  have hcomap : (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).comap f =
      IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f Ideal.Quotient.mk_surjective)
  have hmap : (IsLocalRing.maximalIdeal R).map f = IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x}) := by
    rw [← hcomap, Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective]
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
  have hsm : ∀ i ∈ s, i ∈ IsLocalRing.maximalIdeal R := fun i hi => hs_span ▸ Submodule.subset_span hi
  have hxs : x ∈ Submodule.span R (s : Set R) := hs_span ▸ hx
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hxs
  obtain ⟨j, hj, hcj⟩ : ∃ j ∈ s, c j ∉ IsLocalRing.maximalIdeal R := by
    by_contra h
    push_neg at h
    apply hx2
    rw [← hc, pow_two]
    exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_mul (h i hi) (hsm i hi)
  have hunit : IsUnit (f (c j)) := (IsLocalRing.notMem_maximalIdeal.mp hcj).map f
  have hspan : IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x}) = Ideal.span (f '' ↑(s.erase j)) := by
    apply le_antisymm
    · rw [← hmap, ← hs_span]
      change Ideal.map f (Ideal.span (s : Set R)) ≤ _
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      by_cases hij : i = j
      · subst hij
        have h0 : f (∑ a ∈ s, c a • a) = 0 := by
          rw [hc]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
        rw [← Finset.add_sum_erase s _ hi, map_add, map_sum] at h0
        have hmem : f (c i) * f i ∈ Ideal.span (f '' ↑(s.erase i)) := by
          have h1 : f (c i • i) = -∑ k ∈ s.erase i, f (c k • k) := eq_neg_of_add_eq_zero_left h0
          rw [smul_eq_mul, map_mul] at h1
          rw [h1]
          refine (Ideal.neg_mem_iff _).mpr (Ideal.sum_mem _ fun k hk => ?_)
          rw [smul_eq_mul, map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, hk, rfl⟩)
        obtain ⟨u, hu⟩ := hunit
        have h2 := Ideal.mul_mem_left _ (↑u⁻¹ : R ⧸ Ideal.span {x}) hmem
        rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
      · exact Ideal.subset_span ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have : i ∈ (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).comap f :=
        hcomap ▸ hsm i (Finset.mem_of_mem_erase hi)
      exact this
  rw [hspan, ← hs_card, ← Finset.card_erase_add_one hj]
  gcongr
  exact (Submodule.spanFinrank_span_le_ncard_of_finite ((s.erase j).finite_toSet.image _)).trans
    ((Set.ncard_image_le (s.erase j).finite_toSet).trans (Set.ncard_coe_finset _).le)

private theorem natCast_le_of_add_one_le_of_le_add_one {D : WithBot ℕ∞} {k n : ℕ} (h1 : k + 1 ≤ n)
    (h2 : (n : WithBot ℕ∞) ≤ D + 1) : (k : WithBot ℕ∞) ≤ D := by
  induction D using WithBot.recBotCoe with
  | bot => simp at h2
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.mpr le_top
    | coe d =>
      have h3 : n ≤ d + 1 := by exact_mod_cast h2
      exact_mod_cast (by omega : k ≤ d)

private theorem isRegularLocalRing_quotient_span_singleton {R : Type*} [CommRing R] [IsRegularLocalRing R] {x : R}
    (hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2) (hx : x ∈ IsLocalRing.maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})] : IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  have hF1 := spanFinrank_maximalIdeal_quotient_add_one_le hx2 hx
  have hkrull : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    have := Ideal.height_le_ringKrullDim_quotient_add_one (p := IsLocalRing.maximalIdeal R) hx
    rwa [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at this
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at hkrull
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (natCast_le_of_add_one_le_of_le_add_one hF1 hkrull)

theorem isDomain_of_isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  suffices h : ∀ (n : ℕ) (S : Type _) [CommRing S] [IsRegularLocalRing S],
      (IsLocalRing.maximalIdeal S).spanFinrank = n → IsDomain S from h _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S _ _ hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hbot : IsLocalRing.maximalIdeal S = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hn
    have : (⊥ : Ideal S).IsPrime := hbot ▸ (IsLocalRing.maximalIdeal.isMaximal S).isPrime
    exact IsDomain.of_bot_isPrime S
  set m := IsLocalRing.maximalIdeal S with hm
  have hdim : ringKrullDim S = n := by
    rw [← hn]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hmfg : m.FG := IsNoetherian.noetherian m
  have hjac : m ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hm_ne_bot : m ≠ ⊥ := fun h => by rw [h, Submodule.spanFinrank_bot] at hn; omega
  have hm_ne_sq : ¬ (m ≤ m ^ 2) := by
    intro h
    apply hm_ne_bot
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m hmfg _ hjac
    rwa [smul_eq_mul, ← pow_two]
  have hmin : ∀ P ∈ minimalPrimes S, ¬ (m ≤ P) := by
    intro P hP hle
    have hPm : P = m := le_antisymm (IsLocalRing.le_maximalIdeal hP.1.1.ne_top) hle
    have h0 : m.height = 0 := by
      rw [Ideal.height_eq_zero_iff, ← hPm]; exact hP
    have h0' : ((m.height : ℕ∞) : WithBot ℕ∞) = 0 := by rw [h0]; rfl
    rw [hm, IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim] at h0'
    have : n = 0 := by exact_mod_cast h0'
    omega
  obtain ⟨x, hxm, hx2, hxP⟩ : ∃ x ∈ m, x ∉ m ^ 2 ∧ ∀ P ∈ minimalPrimes S, x ∉ P := by
    by_contra hcon
    push_neg at hcon
    have hfin := minimalPrimes.finite_of_isNoetherianRing S
    have hsub : (m : Set S) ⊆ ⋃ i ∈ (↑(insert (m ^ 2) hfin.toFinset) : Set (Ideal S)),
        ((fun I : Ideal S => I) i : Set S) := by
      intro y hy
      simp only [Finset.coe_insert, Set.Finite.coe_toFinset, Set.mem_insert_iff, Set.mem_iUnion,
        SetLike.mem_coe, exists_prop]
      by_cases h2 : y ∈ m ^ 2
      · exact ⟨m ^ 2, Or.inl rfl, h2⟩
      · obtain ⟨P, hP, hyP⟩ := hcon y hy h2
        exact ⟨P, Or.inr hP, hyP⟩
    obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime (f := fun I : Ideal S => I) (m ^ 2) (m ^ 2)
      (fun i hi h1 _ => by
        simp only [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
        exact (hi.resolve_left h1).1.1)).mp hsub
    simp only [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | hi
    · exact hm_ne_sq hle
    · exact hmin i hi hle
  have hxne : Ideal.span {x} ≠ ⊤ := fun h => by
    rw [Ideal.span_singleton_eq_top] at h
    exact (IsLocalRing.mem_maximalIdeal _).mp hxm h
  have : Nontrivial (S ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hxne
  have : IsLocalRing (S ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have := isRegularLocalRing_quotient_span_singleton hx2 hxm
  have hF1 := spanFinrank_maximalIdeal_quotient_add_one_le hx2 hxm
  have hn' : (IsLocalRing.maximalIdeal S).spanFinrank = n := hn
  have hdom : IsDomain (S ⧸ Ideal.span {x}) := ih _ (by omega) _ rfl
  have hprime : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  obtain ⟨P, hPmin, hPx⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Ideal.span {x}) bot_le
  have hPprime : P.IsPrime := hPmin.1.1
  have hxP' : x ∉ P := hxP P hPmin
  have hPle : P ≤ m • P := by
    intro p hp
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hPx hp)
    have hr : r ∈ P := (hPprime.mem_or_mem hp).resolve_right hxP'
    rw [smul_eq_mul, mul_comm r x]
    exact Ideal.mul_mem_mul hxm hr
  have hPbot : P = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m P (IsNoetherian.noetherian P) hPle hjac
  have : (⊥ : Ideal S).IsPrime := hPbot ▸ hPprime
  exact IsDomain.of_bot_isPrime S

theorem isEffectiveCartier_library_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I ↔ IsEffectiveCartier I := Iff.rfl

theorem isBlowup_library_iff {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) :
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I ↔ IsBlowup π I := Iff.rfl

theorem isRegular_library_iff (X : Scheme.{u}) : Desingularization.WeakFactorization.IsRegularScheme X ↔ IsRegular X := Iff.rfl

theorem isRSOP_of_library {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} {z : Fin n → R}
    (h₁ : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) (h₂ : ringKrullDim R = n) :
    IsRegularSystemOfParameters R n z := ⟨h₁, h₂.symm⟩

def complOpens {X : Scheme.{u}} (Z : Closeds X) : X.Opens :=
  ⟨(Z : Set X)ᶜ, Z.isClosed.isOpen_compl⟩

theorem coe_complOpens {X : Scheme.{u}} (Z : Closeds X) :
    ((complOpens Z : X.Opens) : Set X) = (Z : Set X)ᶜ := rfl

theorem preimage_complOpens {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : Closeds Y) :
    f ⁻¹ᵁ complOpens Z = complOpens (preimageCloseds f Z) := by
  rfl

def clopenCompl {X : Scheme.{u}} (W : X.Opens) (hW : IsClopen (W : Set X)) : X.Opens :=
  complOpens ⟨W, hW.isClosed⟩

theorem isClopen_clopenCompl {X : Scheme.{u}} (W : X.Opens) (hW : IsClopen (W : Set X)) :
    IsClopen (clopenCompl W hW : Set X) := by
  exact hW.compl

theorem closeds_eq_bot_of_empty {X : Scheme.{u}} {Z : Closeds X} (h : (Z : Set X) = ∅) : Z = ⊥ :=
  Closeds.ext (h.trans Closeds.coe_bot.symm)

theorem preimageCloseds_eq_empty {X Y : Scheme.{u}} (f : X ⟶ Y) {Z : Closeds Y} (h : (Z : Set Y) = ∅) :
    (preimageCloseds f Z : Set X) = ∅ := by
  show f.base ⁻¹' (Z : Set Y) = ∅
  rw [h, Set.preimage_empty]

theorem inter_preimage_compl_eq_empty {A B : Scheme.{u}} (g : A ⟶ B) {S : Set A} {Z Z' : Set B}
    (h : S ⊆ g.base ⁻¹' Z') (hZ : Z' ⊆ Z) : S ∩ g.base ⁻¹' Zᶜ = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
    iff_false, not_and, not_not]
  exact fun hx => hZ (h hx)

theorem exists_affineOpen_mem {X : Scheme.{u}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hU, hxU, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨⟨U, hU⟩, hxU⟩

theorem isLocallyNoetherian_of_isSpaceOver {X : Scheme.{u}} {k : Type u} [Field k]
    {s : X ⟶ Spec (CommRingCat.of k)} (h : IsSpaceOver s) : IsLocallyNoetherian X := by
  obtain ⟨-, -, hlft, -⟩ := h
  exact LocallyOfFiniteType.isLocallyNoetherian s

theorem isLocallyNoetherian_of_isBlowup {X X' : Scheme.{u}} [IsLocallyNoetherian X] {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : IsBlowup π I) : IsLocallyNoetherian X' := by
  have := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (π := π) (I := I) h
  exact LocallyOfFiniteType.isLocallyNoetherian π

theorem exists_rsop (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    ∃ (n : ℕ) (z : Fin n → R), IsRegularSystemOfParameters R n z := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hs
  have hcard : hfin.toFinset.card = (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hfin.encard_eq_coe_toFinset_card] at hs
    exact_mod_cast hs
  refine ⟨hfin.toFinset.card, fun i => (hfin.toFinset.equivFin.symm i : R), ?_, ?_⟩
  · have hr : Set.range (fun i => (hfin.toFinset.equivFin.symm i : R)) = s := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
      · intro hx
        exact ⟨hfin.toFinset.equivFin ⟨x, hfin.mem_toFinset.2 hx⟩, by simp⟩
    rw [hr]
    exact hspan
  · rw [hcard]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal

private theorem spanFinrank_maximalIdeal_le_of_le_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (J : Ideal R) (hJ : J ≤ IsLocalRing.maximalIdeal R ^ 2) [IsLocalRing (R ⧸ J)] :
    (IsLocalRing.maximalIdeal R).spanFinrank ≤ (IsLocalRing.maximalIdeal (R ⧸ J)).spanFinrank := by
  classical
  set f := Ideal.Quotient.mk J with hf
  have hcomap : (IsLocalRing.maximalIdeal (R ⧸ J)).comap f = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f Ideal.Quotient.mk_surjective)
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal (R ⧸ J)))
  choose g hg using fun y : R ⧸ J => Ideal.Quotient.mk_surjective y
  have hfg : f '' (g '' ↑s) = ↑s := by
    rw [Set.image_image]; simp [hf, hg]
  have key : IsLocalRing.maximalIdeal R = Ideal.span (g '' ↑s) := by
    apply le_antisymm
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
        (IsNoetherian.noetherian _) (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
      intro a ha
      have h1 : f a ∈ Ideal.map f (Ideal.span (g '' ↑s)) := by
        rw [Ideal.map_span, hfg]
        change f a ∈ Submodule.span (R ⧸ J) (s : Set (R ⧸ J))
        rw [hs_span, ← Ideal.mem_comap, hcomap]
        exact ha
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective,
        Ideal.mk_ker] at h1
      have h2 : J ≤ IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R := by
        rw [smul_eq_mul, ← pow_two]; exact hJ
      exact (sup_le_sup_left h2 _) h1
    · rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rw [← hcomap, SetLike.mem_coe, Ideal.mem_comap, hf, hg]
      exact hs_span ▸ Submodule.subset_span hy
  rw [key, ← hs_card]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (s.finite_toSet.image _)).trans
    ((Set.ncard_image_le s.finite_toSet).trans (Set.ncard_coe_finset s).le)

private theorem comap_mk_span_image_eq_sup {R : Type*} [CommRing R] (I : Ideal R) (S : Set R) :
    (Ideal.span (Ideal.Quotient.mk I '' S)).comap (Ideal.Quotient.mk I) = Ideal.span S ⊔ I := by
  rw [← Ideal.map_span, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

private theorem exists_rsop_of_isRegularLocalRing_quotient_of_spanFinrank : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    (IsLocalRing.maximalIdeal R).spanFinrank = n → ∀ (J : Ideal R), IsRegularLocalRing (R ⧸ J) →
    ∃ (k : ℕ) (z : Fin k → R) (T : Finset (Fin k)),
      IsRegularSystemOfParameters R k z ∧ J = Ideal.span (z '' (T : Set (Fin k))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R _ _ hn J hJ
  classical
  have hdim : ringKrullDim R = n := by
    rw [← hn]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have hJtop : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp (by have := hJ; infer_instance)
  have hJm : J ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hJtop
  by_cases hsq : J ≤ IsLocalRing.maximalIdeal R ^ 2
  · have hJbot : J = ⊥ := by
      by_contra hne
      have := isDomain_of_isRegularLocalRing R
      obtain ⟨r, hrJ, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hlt := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk J)
        Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hr0)
        (Ideal.Quotient.eq_zero_iff_mem.mpr hrJ)
      have := hJ
      have hle := spanFinrank_maximalIdeal_le_of_le_sq J hsq
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ J), hdim, ← hn] at hlt
      have : (IsLocalRing.maximalIdeal (R ⧸ J)).spanFinrank + 1 ≤
          (IsLocalRing.maximalIdeal R).spanFinrank := by exact_mod_cast hlt
      omega
    obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
    refine ⟨s.card, fun i => (s.equivFin.symm i : R), ∅, ⟨?_, ?_⟩, ?_⟩
    · have hr : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
        · intro hy; exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
      rw [hr]; exact hs_span
    · rw [hs_card, hdim, hn]
    · simp [hJbot]
  · obtain ⟨x, hxJ, hx2⟩ := Set.not_subset.mp hsq
    have hxm : x ∈ IsLocalRing.maximalIdeal R := hJm hxJ
    have hIJ : Ideal.span {x} ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr hxJ
    have hIne : Ideal.span {x} ≠ ⊤ := ne_top_of_le_ne_top hJtop hIJ
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hIne
    have : IsLocalRing (R ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hreg' : IsRegularLocalRing (R ⧸ Ideal.span {x}) := isRegularLocalRing_quotient_span_singleton hx2 hxm
    have hF1 := spanFinrank_maximalIdeal_quotient_add_one_le hx2 hxm
    have hkrull : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
      have := Ideal.height_le_ringKrullDim_quotient_add_one (p := IsLocalRing.maximalIdeal R) hxm
      rwa [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at this
    have hcomap : (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).comap
        (Ideal.Quotient.mk (Ideal.span {x})) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have hJ' : IsRegularLocalRing
        ((R ⧸ Ideal.span {x}) ⧸ J.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
      have := hJ
      exact IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ).symm
    obtain ⟨k, z', T', ⟨hz'span, hz'dim⟩, hJ'eq⟩ := ih _ (by omega) (R ⧸ Ideal.span {x}) rfl _ hJ'
    choose w hw using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (z' i)
    have hz' : z' = Ideal.Quotient.mk (Ideal.span {x}) ∘ w := funext fun i => (hw i).symm
    refine ⟨k + 1, Fin.cons x w, insert 0 (T'.map (Fin.succEmb k)), ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.range_cons, Ideal.span_insert, ← hcomap, ← hz'span, hz', Set.range_comp,
        comap_mk_span_image_eq_sup, sup_comm]
    · have h1 : ((IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) = k := by
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal, hz'dim]
      have h1' : (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = k := by
        exact_mod_cast h1
      have h2 : (n : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) + 1 := by
        rw [← hdim, hz'dim]; exact hkrull
      have h2' : n ≤ k + 1 := by exact_mod_cast h2
      rw [hdim]
      have h3 : n = k + 1 := by omega
      rw [h3]
    · have hJc : J = (J.map (Ideal.Quotient.mk (Ideal.span {x}))).comap
          (Ideal.Quotient.mk (Ideal.span {x})) := by
        rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
          sup_eq_left.mpr hIJ]
      have himg : (Fin.cons x w : Fin (k + 1) → R) '' ↑(insert 0 (T'.map (Fin.succEmb k))) =
          insert x (w '' ↑T') := by
        simp [Set.image_insert_eq, Set.image_image]
      rw [hJc, hJ'eq, hz', Set.image_comp, comap_mk_span_image_eq_sup, himg, Ideal.span_insert, sup_comm]

theorem exists_rsop_of_isRegularLocalRing_quotient (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (J : Ideal R) (hJ : IsRegularLocalRing (R ⧸ J)) :
    ∃ (n : ℕ) (z : Fin n → R) (T : Finset (Fin n)),
      IsRegularSystemOfParameters R n z ∧ J = Ideal.span (z '' (T : Set (Fin n))) :=
  exists_rsop_of_isRegularLocalRing_quotient_of_spanFinrank _ R rfl J hJ

theorem isRegularLocalRing_quotient_map_germ {V : Scheme.{u}} (C : V.IdealSheafData)
    (hC : Desingularization.WeakFactorization.IsRegularScheme C.subscheme) (y : V) (hy : y ∈ (C.support : Set V))
    (U : V.affineOpens) (hyU : y ∈ U.1) :
    IsRegularLocalRing
      (V.presheaf.stalk y ⧸ Ideal.map (V.presheaf.germ U.1 y hyU).hom (C.ideal U)) := by
  classical
  obtain ⟨x, rfl⟩ : y ∈ Set.range C.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hy
  have hreg : IsRegularLocalRing (C.subscheme.presheaf.stalk x) := hC x
  have hsurj : Function.Surjective (C.subschemeι.stalkMap x).hom :=
    C.subschemeι.stalkMap_surjective x
  have hW : IsAffineOpen (C.subschemeι ⁻¹ᵁ U.1) := U.2.preimage C.subschemeι
  have hxW : x ∈ C.subschemeι ⁻¹ᵁ U.1 := hyU
  have hzero : ∀ a : Γ(V, U.1), a ∈ C.ideal U → (C.subschemeι.app U.1).hom a = 0 := by
    intro a ha
    rw [← RingHom.mem_ker, Scheme.IdealSheafData.ker_subschemeι_app]
    exact ha
  have hker : RingHom.ker (C.subschemeι.stalkMap x).hom =
      Ideal.map (V.presheaf.germ U.1 (C.subschemeι x) hyU).hom (C.ideal U) := by
    apply le_antisymm
    · intro s hs
      rw [RingHom.mem_ker] at hs
      let _ := V.presheaf.algebra_section_stalk ⟨C.subschemeι x, hyU⟩
      have hloc := U.2.isLocalization_stalk ⟨C.subschemeι x, hyU⟩
      obtain ⟨⟨a, t⟩, hat⟩ :=
        IsLocalization.surj (U.2.primeIdealOf ⟨C.subschemeι x, hyU⟩).asIdeal.primeCompl s
      simp only at hat
      have ht : IsUnit (algebraMap Γ(V, U.1) (V.presheaf.stalk (C.subschemeι x)) (t : Γ(V, U.1))) :=
        IsLocalization.map_units _ t
      have hga : (C.subschemeι.stalkMap x).hom
          (algebraMap Γ(V, U.1) (V.presheaf.stalk (C.subschemeι x)) a) = 0 := by
        rw [← hat, map_mul, hs, zero_mul]
      have hga' : (C.subscheme.presheaf.germ (C.subschemeι ⁻¹ᵁ U.1) x hxW).hom
          ((C.subschemeι.app U.1).hom a) = 0 := by
        exact (Scheme.Hom.germ_stalkMap_apply C.subschemeι U.1 x hyU a).symm.trans hga
      let _ := C.subscheme.presheaf.algebra_section_stalk ⟨x, hxW⟩
      have hlocW := hW.isLocalization_stalk ⟨x, hxW⟩
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
        (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl (C.subscheme.presheaf.stalk x) _).mp hga'
      obtain ⟨s', hs'0⟩ := Scheme.IdealSheafData.subschemeι_app_surjective C U (m : Γ(C.subscheme, C.subschemeι ⁻¹ᵁ U.1))
      have hs' : (C.subschemeι.app U.1).hom s' = (m : Γ(C.subscheme, C.subschemeι ⁻¹ᵁ U.1)) := hs'0
      have hmu : IsUnit (algebraMap Γ(C.subscheme, C.subschemeι ⁻¹ᵁ U.1) (C.subscheme.presheaf.stalk x)
          (m : Γ(C.subscheme, C.subschemeι ⁻¹ᵁ U.1))) := IsLocalization.map_units _ m
      have hs'u : IsUnit (V.presheaf.germ U.1 (C.subschemeι x) hyU s') := by
        apply isUnit_of_map_unit (C.subschemeι.stalkMap x).hom
        refine (Scheme.Hom.germ_stalkMap_apply C.subschemeι U.1 x hyU s').symm ▸ ?_
        rw [hs']
        exact hmu
      have hsa : s' * a ∈ C.ideal U := by
        rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, map_mul]
        rw [hs']
        exact hm
      have hmem : V.presheaf.germ U.1 (C.subschemeι x) hyU s' *
          V.presheaf.germ U.1 (C.subschemeι x) hyU a ∈
          Ideal.map (V.presheaf.germ U.1 (C.subschemeι x) hyU).hom (C.ideal U) := by
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ hsa
      have hamem : algebraMap Γ(V, U.1) (V.presheaf.stalk (C.subschemeι x)) a ∈
          Ideal.map (V.presheaf.germ U.1 (C.subschemeι x) hyU).hom (C.ideal U) :=
        (Ideal.unit_mul_mem_iff_mem _ hs'u).mp hmem
      rw [← hat] at hamem
      exact (Ideal.mul_unit_mem_iff_mem _ ht).mp hamem
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply, hzero a ha, map_zero]
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm

theorem map_germ_top {V : Scheme.{u}} (U : V.affineOpens) (y : V) (hyU : y ∈ U.1) :
    Ideal.map (V.presheaf.germ U.1 y hyU).hom ((⊤ : V.IdealSheafData).ideal U) = ⊤ := by
  simp only [Scheme.IdealSheafData.ideal_top, Pi.top_apply]
  exact Ideal.map_top _

theorem map_germ_bot {V : Scheme.{u}} (U : V.affineOpens) (y : V) (hyU : y ∈ U.1) :
    Ideal.map (V.presheaf.germ U.1 y hyU).hom ((⊥ : V.IdealSheafData).ideal U) = ⊥ := by
  simp

private theorem exists_mem_map_le_map_of_isLocalization {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (I J : Ideal R) (hI : I.FG)
    (h : I.map (algebraMap R A) ≤ J.map (algebraMap R A)) :
    ∃ s ∈ M, ∀ (B : Type u) [CommRing B] (ψ : R →+* B), IsUnit (ψ s) → I.map ψ ≤ J.map ψ := by
  classical
  obtain ⟨G, rfl⟩ := hI
  have key : ∀ e ∈ G, ∃ m ∈ M, m * e ∈ J := fun e he =>
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M A J e).1
      (h (Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.2 he))))
  choose! m hmM hmJ using key
  refine ⟨∏ e ∈ G, m e, prod_mem fun e he => hmM e he, ?_⟩
  intro B _ ψ hs
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨e, he, rfl⟩
  have he' : e ∈ G := Finset.mem_coe.1 he
  have hu : IsUnit (ψ (m e)) := isUnit_of_dvd_unit (map_dvd ψ (Finset.dvd_prod_of_mem m he')) hs
  rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
  exact Ideal.mem_map_of_mem ψ (hmJ e he')

private theorem exists_mem_map_eq_map_of_isLocalization {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (I J : Ideal R) (hI : I.FG) (hJ : J.FG)
    (h : I.map (algebraMap R A) = J.map (algebraMap R A)) :
    ∃ s ∈ M, ∀ (B : Type u) [CommRing B] (ψ : R →+* B), IsUnit (ψ s) → I.map ψ = J.map ψ := by
  obtain ⟨s₁, hs₁, h₁⟩ := exists_mem_map_le_map_of_isLocalization M I J hI h.le
  obtain ⟨s₂, hs₂, h₂⟩ := exists_mem_map_le_map_of_isLocalization M J I hJ h.ge
  refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, fun B _ ψ hs => ?_⟩
  rw [map_mul] at hs
  exact le_antisymm (h₁ B ψ (isUnit_of_mul_isUnit_left hs)) (h₂ B ψ (isUnit_of_mul_isUnit_right hs))

private theorem span_image_eq_of_eq_mul_isUnit {A : Type u} {ι : Type*} [CommRing A] (z w u : ι → A)
    (hu : ∀ i, IsUnit (u i)) (h : ∀ i, w i = z i * u i) (T : Set ι) :
    Ideal.span (w '' T) = Ideal.span (z '' T) := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, hi, rfl⟩
  · rw [SetLike.mem_coe, h i]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · have hzi : z i = w i * ↑(hu i).unit⁻¹ := by rw [h i, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [SetLike.mem_coe, hzi]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

theorem hasSNCWithAt_of_germs {V : Scheme.{u}} [IsLocallyNoetherian V] (E K : V.IdealSheafData) (y : V)
    (hreg : IsRegularLocalRing (V.presheaf.stalk y)) (n : ℕ) (z : Fin n → V.presheaf.stalk y)
    (hz : IsRegularSystemOfParameters (V.presheaf.stalk y) n z) (S T : Finset (Fin n))
    (U : V.affineOpens) (hyU : y ∈ U.1)
    (hE : Ideal.map (V.presheaf.germ U.1 y hyU).hom (E.ideal U) = Ideal.span {∏ i ∈ S, z i})
    (hK : Ideal.map (V.presheaf.germ U.1 y hyU).hom (K.ideal U) =
      Ideal.span (z '' (T : Set (Fin n)))) :
    HasSNCWithAt E K y := by
  classical
  refine ⟨hreg, ?_⟩
  let _ : Algebra Γ(V, U.1) (V.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf (⟨y, hyU⟩ : U.1)
  have hloc := U.2.isLocalization_stalk ⟨y, hyU⟩
  have := IsLocallyNoetherian.component_noetherian (X := V) U
  have hfg : ∀ I : Ideal Γ(V, U.1), I.FG := fun I => IsNoetherian.noetherian I
  have hlift : ∀ i, ∃ x : Γ(V, U.1) × (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl,
      IsLocalization.mk' (V.presheaf.stalk y) x.1 x.2 = z i :=
    fun i => IsLocalization.mk'_surjective _ (z i)
  choose x hx using hlift
  have hwu : ∀ i, algebraMap Γ(V, U.1) (V.presheaf.stalk y) (x i).1 =
      z i * algebraMap Γ(V, U.1) (V.presheaf.stalk y) ((x i).2 : Γ(V, U.1)) := by
    intro i
    rw [← hx i]
    exact (IsLocalization.mk'_spec _ _ _).symm
  have hunit : ∀ i, IsUnit (algebraMap Γ(V, U.1) (V.presheaf.stalk y) ((x i).2 : Γ(V, U.1))) :=
    fun i => IsLocalization.map_units _ (x i).2
  have hspan : ∀ T' : Set (Fin n),
      Ideal.span ((fun i => algebraMap Γ(V, U.1) (V.presheaf.stalk y) (x i).1) '' T') =
        Ideal.span (z '' T') :=
    span_image_eq_of_eq_mul_isUnit z _ _ hunit hwu
  have hprod : Ideal.span {algebraMap Γ(V, U.1) (V.presheaf.stalk y) (∏ i ∈ S, (x i).1)} =
      Ideal.span {∏ i ∈ S, z i} := by
    rw [map_prod, Finset.prod_congr rfl (fun i _ => hwu i), Finset.prod_mul_distrib,
      Ideal.span_singleton_mul_right_unit (IsUnit.prod_iff.mpr fun i _ => hunit i)]
  obtain ⟨s₁, hs₁, hE'⟩ := exists_mem_map_eq_map_of_isLocalization (A := V.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (E.ideal U) (Ideal.span {∏ i ∈ S, (x i).1})
    (hfg _) (hfg _) (by rw [Ideal.map_span, Set.image_singleton, hprod]; exact hE)
  obtain ⟨s₂, hs₂, hK'⟩ := exists_mem_map_eq_map_of_isLocalization (A := V.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (K.ideal U)
    (Ideal.span ((fun i => (x i).1) '' (T : Set (Fin n))))
    (hfg _) (hfg _) (by rw [Ideal.map_span, Set.image_image, hspan]; exact hK)
  have hyh : y ∈ V.basicOpen (s₁ * s₂) :=
    (V.mem_basicOpen _ y hyU).2
      ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).2 (mul_mem hs₁ hs₂))
  let ρ := (V.presheaf.map (homOfLE (V.basicOpen_le (s₁ * s₂))).op).hom
  have hρ : IsUnit (ρ (s₁ * s₂)) := RingedSpace.isUnit_res_basicOpen _ _
  rw [map_mul] at hρ
  have hu₁ : IsUnit (ρ s₁) := isUnit_of_mul_isUnit_left hρ
  have hu₂ : IsUnit (ρ s₂) := isUnit_of_mul_isUnit_right hρ
  refine ⟨V.affineBasicOpen (s₁ * s₂), hyh, n, fun i => ρ (x i).1, S, T, ?_, ?_, ?_⟩
  · have hw : IsRegularSystemOfParameters (V.presheaf.stalk y) n
        (fun i => algebraMap Γ(V, U.1) (V.presheaf.stalk y) (x i).1) := by
      refine ⟨?_, hz.2⟩
      rw [← Set.image_univ, hspan, Set.image_univ]
      exact hz.1
    have hgerm : (fun i => V.presheaf.germ (V.affineBasicOpen (s₁ * s₂)).1 y hyh (ρ (x i).1)) =
        fun i => algebraMap Γ(V, U.1) (V.presheaf.stalk y) (x i).1 :=
      funext fun i => TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hgerm]
    exact hw
  · have h1 : E.ideal (V.affineBasicOpen (s₁ * s₂)) = Ideal.map ρ (E.ideal U) :=
      (E.map_ideal_basicOpen U (s₁ * s₂)).symm
    rw [h1, hE' _ ρ hu₁, Ideal.map_span, Set.image_singleton, map_prod]
    rfl
  · have h2 : K.ideal (V.affineBasicOpen (s₁ * s₂)) = Ideal.map ρ (K.ideal U) :=
      (K.map_ideal_basicOpen U (s₁ * s₂)).symm
    rw [h2, hK' _ ρ hu₂, Ideal.map_span, Set.image_image]
    rfl

theorem isStrictNormalCrossingsAt_of_hasSNCWithAt {Y : Scheme.{u}} {E K : Y.IdealSheafData} {y : Y}
    (h : HasSNCWithAt E K y) : IsStrictNormalCrossingsAt E y := by
  obtain ⟨hr, U, hy, n, f, J₁, J₂, hf, hE, -⟩ := h
  exact ⟨hr, U, hy, n, f, J₁, hf, hE⟩

theorem isStrictNormalCrossings_of_empty {V : Scheme.{u}} [IsLocallyNoetherian V] (hV : IsRegular V)
    (Z : Closeds V) (hZ : (Z : Set V) = ∅) :
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal Z) := by
  obtain rfl := closeds_eq_bot_of_empty hZ
  rw [Scheme.IdealSheafData.vanishingIdeal_bot]
  intro y
  have := hV y
  obtain ⟨n, z, hz⟩ := exists_rsop (V.presheaf.stalk y)
  obtain ⟨U, hyU⟩ := exists_affineOpen_mem y
  exact isStrictNormalCrossingsAt_of_hasSNCWithAt
    (hasSNCWithAt_of_germs ⊤ ⊥ y (hV y) n z hz ∅ ∅ U hyU
      (by rw [map_germ_top, Finset.prod_empty, Ideal.span_singleton_one])
      (by rw [map_germ_bot, Finset.coe_empty, Set.image_empty, Ideal.span_empty]))

theorem isSNCCentre_top_of_isRegular_subscheme {V : Scheme.{u}} [IsLocallyNoetherian V]
    (hV : IsRegular V) (C : V.IdealSheafData) (hC : Desingularization.WeakFactorization.IsRegularScheme C.subscheme) :
    IsSNCCentre ⊤ C := by
  intro y hy
  have := hV y
  obtain ⟨U, hyU⟩ := exists_affineOpen_mem y
  obtain ⟨n, z, T, hz, hJ⟩ := exists_rsop_of_isRegularLocalRing_quotient (V.presheaf.stalk y) _
    (isRegularLocalRing_quotient_map_germ C hC y hy U hyU)
  exact hasSNCWithAt_of_germs ⊤ C y (hV y) n z hz ∅ T U hyU
    (by rw [map_germ_top, Finset.prod_empty, Ideal.span_singleton_one]) hJ

private theorem notMem_span_erase_of_isRegularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
    {z : Fin n → R} (hz : IsRegularSystemOfParameters R n z) (i : Fin n) :
    z i ∉ Ideal.span (z '' ↑(Finset.univ.erase i)) := by
  intro h
  have hm : IsLocalRing.maximalIdeal R = Ideal.span (z '' ↑(Finset.univ.erase i)) := by
    rw [← hz.1]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; exact h
      · exact Ideal.subset_span ⟨j, by simp [hj], rfl⟩
    · exact Ideal.span_mono (Set.image_subset_range _ _)
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R := R)
  rw [← hz.2, hm] at h1
  have h2 : (Ideal.span (z '' ↑(Finset.univ.erase i))).spanFinrank ≤ n - 1 := by
    calc _ ≤ (z '' ↑(Finset.univ.erase i)).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
      _ ≤ (↑(Finset.univ.erase i) : Set (Fin n)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = n - 1 := by
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
  have h3 : (n : WithBot ℕ∞) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := h1.trans (by exact_mod_cast h2)
  have h4 : n ≤ n - 1 := by exact_mod_cast h3
  have h5 := i.pos
  omega

private theorem natCast_sub_one_le_of_le_add_one {n : ℕ} {D : WithBot ℕ∞} (h0 : 0 ≤ D)
    (h : (n : WithBot ℕ∞) ≤ D + 1) : ((n - 1 : ℕ) : WithBot ℕ∞) ≤ D := by
  induction D using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      show ((((n - 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) ≤ ((⊤ : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.2 le_top
    | coe m =>
      have hnm : n ≤ m + 1 := by exact_mod_cast h
      show ((((n - 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) ≤ (((m : ℕ∞)) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.2 (by exact_mod_cast (by omega : n - 1 ≤ m))

private theorem prime_of_isRegularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
    {z : Fin n → R} (hz : IsRegularSystemOfParameters R n z) (i : Fin n) : Prime (z i) := by
  classical
  have hzi : z i ∈ IsLocalRing.maximalIdeal R := hz.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hne : Ideal.span {z i} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (IsLocalRing.mem_maximalIdeal _).1 hzi
  have : Nontrivial (R ⧸ Ideal.span {z i}) := Ideal.Quotient.nontrivial_iff.2 hne
  set Q := R ⧸ Ideal.span {z i}
  let mk := Ideal.Quotient.mk (Ideal.span {z i})
  have hsurj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have : IsLocalRing Q := IsLocalRing.of_surjective' mk hsurj
  have hmax : IsLocalRing.maximalIdeal Q = Ideal.span (mk '' (z '' ↑(Finset.univ.erase i))) := by
    have e1 : IsLocalRing.maximalIdeal Q = Ideal.span (mk '' Set.range z) := by
      rw [← Ideal.map_span, hz.1]
      conv_lhs => rw [← Ideal.map_comap_of_surjective mk hsurj (IsLocalRing.maximalIdeal Q)]
      congr 1
      exact IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective mk hsurj (K := IsLocalRing.maximalIdeal Q))
    rw [e1]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j = i
      · subst hj
        have : mk (z j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        rw [this]; exact zero_mem _
      · exact Ideal.subset_span ⟨z j, ⟨j, by simp [hj], rfl⟩, rfl⟩
    · exact Ideal.span_mono (Set.image_mono (Set.image_subset_range _ _))
  have hreg : IsRegularLocalRing Q := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have h2 : (IsLocalRing.maximalIdeal Q).spanFinrank ≤ n - 1 := by
      rw [hmax]
      calc _ ≤ (mk '' (z '' ↑(Finset.univ.erase i))).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
        _ ≤ (z '' ↑(Finset.univ.erase i)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ (↑(Finset.univ.erase i) : Set (Fin n)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = n - 1 := by
            rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
    have hdim : (n : WithBot ℕ∞) ≤ ringKrullDim Q + 1 := by
      have hs : ({z i} : Set R) ⊆ Ring.jacobson R := by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact Set.singleton_subset_iff.2 hzi
      have := ringKrullDim_le_ringKrullDim_quotient_add_encard ({z i} : Set R) hs
      rw [Set.encard_singleton, hz.2] at *
      exact_mod_cast this
    exact (by exact_mod_cast h2 : ((IsLocalRing.maximalIdeal Q).spanFinrank : WithBot ℕ∞) ≤
      ((n - 1 : ℕ) : WithBot ℕ∞)).trans (natCast_sub_one_le_of_le_add_one ringKrullDim_nonneg_of_nontrivial hdim)
  have hdom := isDomain_of_isRegularLocalRing Q
  have hp : (Ideal.span {z i}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
  have h0 : z i ≠ 0 := fun h => notMem_span_erase_of_isRegularSystemOfParameters hz i (h ▸ zero_mem _)
  exact (Ideal.span_singleton_prime h0).1 hp

private theorem prod_dvd_of_prime_of_forall_dvd {R : Type u} [CommRing R] {ι : Type*} (p : ι → R)
    (hp : ∀ i, Prime (p i)) (hpq : ∀ i j, i ≠ j → ¬ p i ∣ p j) (S : Finset ι) (x : R)
    (hx : ∀ i ∈ S, p i ∣ x) : ∏ i ∈ S, p i ∣ x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨y, rfl⟩ := ih x (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have h1 : p a ∣ (∏ i ∈ S, p i) * y := hx a (Finset.mem_insert_self a S)
    rcases (hp a).dvd_or_dvd h1 with h | h
    · exfalso
      obtain ⟨i, hi, hdvd⟩ := ((hp a).dvd_finsetProd_iff _).1 h
      exact hpq a i (fun hai => ha (hai ▸ hi)) hdvd
    · rw [mul_comm (p a)]
      exact mul_dvd_mul_left _ h

theorem isRadical_span_prod_rsop (R : Type u) [CommRing R] [IsRegularLocalRing R] (n : ℕ)
    (z : Fin n → R) (hz : IsRegularSystemOfParameters R n z) (S : Finset (Fin n)) :
    (Ideal.span {∏ i ∈ S, z i}).IsRadical := by
  classical
  have hp : ∀ i, Prime (z i) := prime_of_isRegularSystemOfParameters hz
  have hpq : ∀ i j, i ≠ j → ¬ z i ∣ z j := by
    intro i j hij hdvd
    apply notMem_span_erase_of_isRegularSystemOfParameters hz j
    have : z j ∈ Ideal.span {z i} := Ideal.mem_span_singleton.2 hdvd
    exact Ideal.span_mono (Set.singleton_subset_iff.2
      (Set.mem_image_of_mem z (by simp [hij] : i ∈ (↑(Finset.univ.erase j) : Set (Fin n))))) this
  intro x hx
  obtain ⟨k, hk⟩ := hx
  rw [Ideal.mem_span_singleton] at hk ⊢
  exact prod_dvd_of_prime_of_forall_dvd z hp hpq S x
    (fun i hi => (hp i).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem z hi).trans hk))

theorem exists_primeSpectrum_stalk_of_specializes {W : Scheme.{u}} {w' w : W} (h : w' ⤳ w) :
    ∃ q : PrimeSpectrum (W.presheaf.stalk w), W.fromSpecStalk w q = w' ∧
      ∀ x : W.presheaf.stalk w, x ∈ q.asIdeal ↔ ¬ IsUnit (W.presheaf.stalkSpecializes h x) := by
  refine ⟨Spec.map (W.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint _), ?_, fun x => ?_⟩
  · have e := Scheme.Hom.comp_apply (Spec.map (W.presheaf.stalkSpecializes h)) (W.fromSpecStalk w)
      (IsLocalRing.closedPoint _)
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_closedPoint] at e
    exact e.symm
  · show W.presheaf.stalkSpecializes h x ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem exists_specializes_of_primeSpectrum_stalk {W : Scheme.{u}} (w : W)
    (q : PrimeSpectrum (W.presheaf.stalk w)) :
    ∃ (w' : W) (h : w' ⤳ w), W.fromSpecStalk w q = w' ∧
      ∀ x : W.presheaf.stalk w, x ∈ q.asIdeal ↔ ¬ IsUnit (W.presheaf.stalkSpecializes h x) := by
  have hq : W.fromSpecStalk w q ⤳ w := by
    have : W.fromSpecStalk w q ∈ Set.range (W.fromSpecStalk w) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  obtain ⟨q', hq', hiff⟩ := exists_primeSpectrum_stalk_of_specializes hq
  have : q' = q := (W.fromSpecStalk w).isEmbedding.injective hq'
  subst this
  exact ⟨_, hq, rfl, hiff⟩

theorem mem_map_germ_vanishingIdeal_iff_forall_prime {W : Scheme.{u}} (Z : Closeds W)
    (w : W) (U : W.affineOpens) (hwU : w ∈ U.1) (a : W.presheaf.stalk w) :
    a ∈ Ideal.map (W.presheaf.germ U.1 w hwU).hom
        ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U) ↔
      ∀ q : PrimeSpectrum (W.presheaf.stalk w), W.fromSpecStalk w q ∈ (Z : Set W) → a ∈ q.asIdeal := by
  set S : Set (PrimeSpectrum Γ(W, U.1)) := U.2.fromSpec ⁻¹' (Z : Set W) with hSdef
  have hS : IsClosed S := Z.isClosed.preimage U.2.fromSpec.continuous
  have hJ : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U = PrimeSpectrum.vanishingIdeal S := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  let _ : Algebra Γ(W, U.1) (W.presheaf.stalk w) := (W.presheaf.germ U.1 w hwU).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (W.presheaf.stalk w) (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨w, hwU⟩
  have hmap : Ideal.map (W.presheaf.germ U.1 w hwU).hom (PrimeSpectrum.vanishingIdeal S) =
      (Ideal.map (W.presheaf.germ U.1 w hwU).hom (PrimeSpectrum.vanishingIdeal S)).radical := by
    have := IsLocalization.map_radical (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl
      (W.presheaf.stalk w) (PrimeSpectrum.vanishingIdeal S)
    rw [(PrimeSpectrum.isRadical_vanishingIdeal S).radical] at this
    exact this
  have e : ∀ q : PrimeSpectrum (W.presheaf.stalk w),
      U.2.fromSpec (Spec.map (W.presheaf.germ U.1 w hwU) q) = W.fromSpecStalk w q := by
    intro q
    have e' : (IsAffineOpen.fromSpecStalk U.2 hwU) q =
        U.2.fromSpec (Spec.map (W.presheaf.germ U.1 w hwU) q) :=
      Scheme.Hom.comp_apply _ _ _
    have e2 : IsAffineOpen.fromSpecStalk U.2 hwU = W.fromSpecStalk w :=
      IsAffineOpen.fromSpecStalk_eq_fromSpecStalk U.2 hwU
    rw [← e2]
    exact e'.symm
  rw [hJ, hmap, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  constructor
  · intro ha q hq
    refine ha q.asIdeal ⟨?_, q.isPrime⟩
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    refine (PrimeSpectrum.mem_vanishingIdeal S f).mp hf
      (PrimeSpectrum.comap (W.presheaf.germ U.1 w hwU).hom q) ?_
    show U.2.fromSpec (Spec.map (W.presheaf.germ U.1 w hwU) q) ∈ (Z : Set W)
    rw [e]
    exact hq
  · rintro ha P ⟨hP, hPp⟩
    refine ha ⟨P, hPp⟩ ?_
    rw [Ideal.map_le_iff_le_comap] at hP
    have hmem : PrimeSpectrum.comap (W.presheaf.germ U.1 w hwU).hom ⟨P, hPp⟩ ∈ S := by
      rw [← hS.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        PrimeSpectrum.mem_zeroLocus]
      exact hP
    change U.2.fromSpec (Spec.map (W.presheaf.germ U.1 w hwU) ⟨P, hPp⟩) ∈ (Z : Set W) at hmem
    rwa [e] at hmem

theorem mem_map_germ_vanishingIdeal_iff {W : Scheme.{u}} [IsLocallyNoetherian W] (Z : Closeds W)
    (w : W) (U : W.affineOpens) (hwU : w ∈ U.1) (a : W.presheaf.stalk w) :
    a ∈ Ideal.map (W.presheaf.germ U.1 w hwU).hom
        ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U) ↔
      ∀ (w' : W) (h : w' ⤳ w), w' ∈ (Z : Set W) →
        ¬ IsUnit (W.presheaf.stalkSpecializes h a) := by
  rw [mem_map_germ_vanishingIdeal_iff_forall_prime]
  constructor
  · intro ha w' h hw'
    obtain ⟨q, hq, hiff⟩ := exists_primeSpectrum_stalk_of_specializes h
    exact (hiff a).mp (ha q (hq ▸ hw'))
  · intro ha q hq
    obtain ⟨w', h, hq', hiff⟩ := exists_specializes_of_primeSpectrum_stalk w q
    exact (hiff a).mpr (ha w' h (hq' ▸ hq))

theorem map_germ_vanishingIdeal_eq {W : Scheme.{u}} [IsLocallyNoetherian W] (Z : Closeds W) (w : W)
    (hreg : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w)
    (hz : IsRegularSystemOfParameters (W.presheaf.stalk w) m z) (S : Finset (Fin m))
    (hS : ∀ (w' : W) (h : w' ⤳ w),
      w' ∈ complOpens Z ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i)))
    (U : W.affineOpens) (hwU : w ∈ U.1) :
    Ideal.map (W.presheaf.germ U.1 w hwU).hom ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U) =
      Ideal.span {∏ i ∈ S, z i} := by
  have hZ : ∀ (w' : W) (h : w' ⤳ w),
      w' ∈ (Z : Set W) ↔ ¬ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i)) := by
    intro w' h
    rw [← hS w' h]
    exact not_not.symm
  ext a
  rw [mem_map_germ_vanishingIdeal_iff Z w U hwU a]
  constructor
  · intro ha
    rw [← (isRadical_span_prod_rsop _ m z hz S).radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, hPp⟩
    obtain ⟨w', h, -, hiff⟩ := exists_specializes_of_primeSpectrum_stalk w ⟨P, hPp⟩
    have hf : (∏ i ∈ S, z i) ∈ P := hP (Ideal.mem_span_singleton_self _)
    exact (hiff a).mpr (ha w' h ((hZ w' h).mpr ((hiff _).mp hf)))
  · intro ha w' h hw'
    obtain ⟨q, -, hiff⟩ := exists_primeSpectrum_stalk_of_specializes h
    have hf : (∏ i ∈ S, z i) ∈ q.asIdeal := (hiff _).mpr ((hZ w' h).mp hw')
    exact (hiff a).mp ((Ideal.span_singleton_le_iff_mem _).mpr hf ha)

theorem isSNCCentre_of_isSncCompatible {W : Scheme.{u}} [IsLocallyNoetherian W] (Z : Closeds W)
    (C : W.IdealSheafData) (h : Desingularization.WeakFactorization.IsSncCompatible W (complOpens Z) C) :
    IsSNCCentre (Scheme.IdealSheafData.vanishingIdeal Z) C := by
  intro w hw
  obtain ⟨hreg, m, z, S, T, hspan, hdim, hS, U, hwU, hC⟩ := h w hw
  have hz := isRSOP_of_library hspan hdim
  exact hasSNCWithAt_of_germs _ C w hreg m z hz S T U hwU
    (map_germ_vanishingIdeal_eq Z w hreg m z hz S hS U hwU) hC

theorem isStrictNormalCrossings_of_isSncComplement {W : Scheme.{u}} [IsLocallyNoetherian W]
    (Z : Closeds W) (h : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (complOpens Z)) :
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal Z) := by
  intro w
  obtain ⟨hreg, m, z, S, hspan, hdim, hS⟩ := h w
  have hz := isRSOP_of_library hspan hdim
  obtain ⟨U, hwU⟩ := exists_affineOpen_mem w
  exact isStrictNormalCrossingsAt_of_hasSNCWithAt
    (hasSNCWithAt_of_germs _ ⊥ w hreg m z hz S ∅ U hwU
      (map_germ_vanishingIdeal_eq Z w hreg m z hz S hS U hwU)
      (by rw [map_germ_bot, Finset.coe_empty, Set.image_empty, Ideal.span_empty]))

theorem isSncComplement_of_isStrictNormalCrossings {W : Scheme.{u}} (Z : Closeds W)
    (h : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal Z)) :
    Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (complOpens Z) := by
  intro w
  obtain ⟨hreg, U, hwU, n, f, J, ⟨hspan, hdim⟩, hI⟩ := h w
  refine ⟨hreg, n, fun i => W.presheaf.germ U.1 w hwU (f i), J, hspan, hdim.symm, ?_⟩
  intro w' hsp
  have hw'U : w' ∈ U.1 := hsp.mem_open U.1.isOpen hwU
  have key : W.presheaf.stalkSpecializes hsp (∏ i ∈ J, W.presheaf.germ U.1 w hwU (f i)) =
      W.presheaf.germ U.1 w' hw'U (∏ i ∈ J, f i) := by
    rw [← map_prod, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  rw [key, ← Scheme.mem_basicOpen W (∏ i ∈ J, f i) w' hw'U]
  have hsupp : w' ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support ↔ w' ∈ (Z : Set W) := by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hw'U, hI, Scheme.zeroLocus_span,
    Scheme.zeroLocus_singleton] at hsupp
  show w' ∉ (Z : Set W) ↔ _
  rw [← hsupp, Set.mem_compl_iff, not_not]
  rfl

theorem isWeakFactorisation_bot_of_hasWF {X₁ X₂ : Scheme.{u}} [IsLocallyNoetherian X₂] (φ : X₁ ⟶ X₂)
    (I : X₂.IdealSheafData) (h : Desingularization.WeakFactorization.HasWeakFactorization φ (I.support : Set X₂)) :
    IsWeakFactorisation φ I ⊥ := by
  obtain ⟨l, V, v, hV, he, hlast, hstep⟩ := h
  have hnoeth : ∀ i, IsLocallyNoetherian (V i) := fun i => by
    obtain ⟨-, -, J, -, hJ⟩ := hV i
    exact isLocallyNoetherian_of_isBlowup ((isBlowup_library_iff _ _).1 hJ)
  have hbot : ∀ i, preimageCloseds (v i) (⊥ : Closeds X₂) = ⊥ := fun i =>
    closeds_eq_bot_of_empty (preimageCloseds_eq_empty _ Closeds.coe_bot)
  have hsub : (I.support : Set X₂) ⊆ ((⊥ : Closeds X₂) : Set X₂) ∪ (I.support : Set X₂) :=
    Set.subset_union_right
  refine ⟨l, V, v, he, hlast, fun i => (hV i).2.1, fun i => ?_, fun i => ?_⟩
  · obtain ⟨-, -, J, hJs, hJ⟩ := hV i
    exact ⟨J, hJs.trans hsub, hJ⟩
  · rcases hstep i with ⟨π, hπ, C, hCreg, hCs, hCb⟩ | ⟨π, hπ, C, hCreg, hCs, hCb⟩
    · have := hnoeth i.castSucc
      refine Or.inl ⟨π, hπ, ?_, C, hCb, ?_, inter_preimage_compl_eq_empty _ hCs hsub⟩
      · exact isStrictNormalCrossings_of_empty (hV _).2.1 _ (preimageCloseds_eq_empty _ Closeds.coe_bot)
      · rw [hbot, Scheme.IdealSheafData.vanishingIdeal_bot]
        exact isSNCCentre_top_of_isRegular_subscheme (hV _).2.1 C hCreg
    · have := hnoeth i.succ
      refine Or.inr ⟨π, hπ, ?_, C, hCb, ?_, inter_preimage_compl_eq_empty _ hCs hsub⟩
      · exact isStrictNormalCrossings_of_empty (hV _).2.1 _ (preimageCloseds_eq_empty _ Closeds.coe_bot)
      · rw [hbot, Scheme.IdealSheafData.vanishingIdeal_bot]
        exact isSNCCentre_top_of_isRegular_subscheme (hV _).2.1 C hCreg

theorem isWeakFactorisation_of_hasWFBd {X₁ X₂ : Scheme.{u}} [IsLocallyNoetherian X₂] (φ : X₁ ⟶ X₂)
    (I : X₂.IdealSheafData) (D₂ : Closeds X₂)
    (h : Desingularization.WeakFactorization.HasWeakFactorizationWithBoundary φ ((I.support : Set X₂) ∪ (complOpens D₂ : Set X₂)ᶜ) (complOpens D₂)) :
    IsWeakFactorisation φ I D₂ := by
  obtain ⟨l, V, v, hV, he, hlast, hstep⟩ := h
  have hnoeth : ∀ i, IsLocallyNoetherian (V i) := fun i => by
    obtain ⟨-, -, -, J, -, hJ⟩ := hV i
    exact isLocallyNoetherian_of_isBlowup ((isBlowup_library_iff _ _).1 hJ)
  have hsnc : ∀ i, IsStrictNormalCrossings
      (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (v i) D₂)) := fun i => by
    have := hnoeth i
    obtain ⟨-, -, hc, -⟩ := hV i
    rw [preimage_complOpens] at hc
    exact isStrictNormalCrossings_of_isSncComplement _ hc
  have hsub : (I.support : Set X₂) ∪ (complOpens D₂ : Set X₂)ᶜ ⊆
      (D₂ : Set X₂) ∪ (I.support : Set X₂) := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl (by simpa [coe_complOpens] using hx)
  refine ⟨l, V, v, he, hlast, fun i => (hV i).2.1, fun i => ?_, fun i => ?_⟩
  · obtain ⟨-, -, -, J, hJs, hJ⟩ := hV i
    exact ⟨J, hJs.trans hsub, hJ⟩
  · rcases hstep i with ⟨π, hπ, C, -, hCs, hCpos, hCb⟩ | ⟨π, hπ, C, -, hCs, hCpos, hCb⟩
    · have := hnoeth i.castSucc
      rw [preimage_complOpens] at hCpos
      exact Or.inl ⟨π, hπ, hsnc _, C, hCb, isSNCCentre_of_isSncCompatible _ C hCpos,
        inter_preimage_compl_eq_empty _ hCs hsub⟩
    · have := hnoeth i.succ
      rw [preimage_complOpens] at hCpos
      exact Or.inr ⟨π, hπ, hsnc _, C, hCb, isSNCCentre_of_isSncCompatible _ C hCpos,
        inter_preimage_compl_eq_empty _ hCs hsub⟩

structure Hyps {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}} (s₂ : X₂ ⟶ Spec (CommRingCat.of k))
    (φ : X₁ ⟶ X₂) (I : X₂.IdealSheafData) (D₂ : Closeds X₂) : Prop where
  space₂ : IsSpaceOver s₂
  reg₂ : IsRegular X₂
  space₁ : IsSpaceOver (φ ≫ s₂)
  reg₁ : IsRegular X₁
  blowup : IsBlowup φ I
  birational : IsBirationalMorphism φ
  snc₂ : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal D₂)
  snc₁ : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds φ D₂))

theorem ne_bot_of_isBlowup_of_birational {X₁ X₂ : Scheme.{u}} [Nonempty X₂] {φ : X₁ ⟶ X₂}
    {I : X₂.IdealSheafData} (hb : IsBlowup φ I) (hbir : IsBirationalMorphism φ) : I ≠ ⊥ := by
  rintro rfl
  obtain ⟨W, hWd, -, hiso⟩ := hbir
  obtain ⟨w, hw⟩ := hWd.nonempty
  have x : X₁ := (φ ⁻¹ᵁ W).ι.base ((inv (φ ∣_ W)).base ⟨w, hw⟩)
  obtain ⟨U, f, hxU, hf, hI⟩ := hb.1 x
  rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.ideal_bot] at hI
  have hf0 : f = 0 := Ideal.span_singleton_eq_bot.1 hI.symm
  have : Nonempty (U.1 : Set X₁) := ⟨⟨x, hxU⟩⟩
  have : Nontrivial Γ(X₁, U.1) := inferInstance
  exact zero_notMem_nonZeroDivisors (hf0 ▸ hf)

theorem integral_case_of_library (hw : Desingularization.WeakFactorization.WeakFactorization.{u}) (k : Type u) [Field k]
    [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X₂ X₁ : Scheme.{u}}
    (s₂ : X₂ ⟶ Spec (CommRingCat.of k)) (φ : X₁ ⟶ X₂) (I : X₂.IdealSheafData) (hint : IsIntegral X₂)
    (h : Hyps s₂ φ I ⊥) : IsWeakFactorisation φ I ⊥ := by
  have := hint
  obtain ⟨-, hsep, hlft, hqc⟩ := h.space₂
  have := isLocallyNoetherian_of_isSpaceOver h.space₂
  exact isWeakFactorisation_bot_of_hasWF φ I
    (hw k p X₂ s₂ h.reg₂ I X₁ φ (ne_bot_of_isBlowup_of_birational h.blowup h.birational)
      ((isBlowup_library_iff φ I).2 h.blowup) h.reg₁)

theorem integral_caseBd_of_library (hw : Desingularization.WeakFactorization.WeakFactorizationWithBoundary.{u}) (k : Type u) [Field k]
    [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X₂ X₁ : Scheme.{u}}
    (s₂ : X₂ ⟶ Spec (CommRingCat.of k)) (φ : X₁ ⟶ X₂) (I : X₂.IdealSheafData) (D₂ : Closeds X₂)
    (hint : IsIntegral X₂) (h : Hyps s₂ φ I D₂) : IsWeakFactorisation φ I D₂ := by
  have := hint
  obtain ⟨-, hsep, hlft, hqc⟩ := h.space₂
  have := isLocallyNoetherian_of_isSpaceOver h.space₂
  have hc₁ : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement X₁ (φ ⁻¹ᵁ complOpens D₂) := by
    rw [preimage_complOpens]
    exact isSncComplement_of_isStrictNormalCrossings _ h.snc₁
  exact isWeakFactorisation_of_hasWFBd φ I D₂
    (hw k p X₂ s₂ h.reg₂ (complOpens D₂) (isSncComplement_of_isStrictNormalCrossings D₂ h.snc₂) I X₁ φ
      (ne_bot_of_isBlowup_of_birational h.blowup h.birational) ((isBlowup_library_iff φ I).2 h.blowup)
      h.reg₁ hc₁)

noncomputable def ncomp (X : Scheme.{u}) : ℕ := (irreducibleComponents X).ncard

theorem isSpaceOver_restrict {k : Type u} [Field k] {X : Scheme.{u}} {s : X ⟶ Spec (CommRingCat.of k)}
    (h : IsSpaceOver s) (W : X.Opens) (hW : IsClosed (W : Set X)) : IsSpaceOver (W.ι ≫ s) := by
  obtain ⟨hred, hsep, hlft, hqc⟩ := h
  have hι : QuasiCompact W.ι := by
    rw [quasiCompact_iff]
    intro U _ hU
    have hce : Topology.IsClosedEmbedding W.ι.base := by
      refine ⟨W.ι.isOpenEmbedding.isEmbedding, ?_⟩
      rw [Scheme.Opens.range_ι]
      exact hW
    exact hce.isCompact_preimage hU
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem isSpaceOver_restrict_source {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}}
    {s₂ : X₂ ⟶ Spec (CommRingCat.of k)} {φ : X₁ ⟶ X₂} (h : IsSpaceOver (φ ≫ s₂)) (W : X₂.Opens)
    (hW : IsClosed (W : Set X₂)) : IsSpaceOver ((φ ∣_ W) ≫ W.ι ≫ s₂) := by
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  exact isSpaceOver_restrict h (φ ⁻¹ᵁ W) (hW.preimage φ.continuous)

theorem isRegular_restrict {X : Scheme.{u}} (h : IsRegular X) (W : X.Opens) :
    IsRegular W.toScheme := by
  intro x
  have := h x.1
  exact IsRegularLocalRing.of_ringEquiv (W.stalkIso x).symm.commRingCatIsoToRingEquiv

private theorem isBlowup_restrict_aux_ec {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    {J : X.IdealSheafData} (hJ : IsEffectiveCartier J) : IsEffectiveCartier (J.comap f) := by
  intro x
  obtain ⟨V, s, hxV, hs, hJV⟩ := hJ (f.base x)
  obtain ⟨g, hgle, hxg⟩ :=
    V.2.exists_basicOpen_le (V := f.opensRange) ⟨f.base x, Set.mem_range_self x⟩ hxV
  have key : ∀ A : X.affineOpens, A = X.affineBasicOpen g →
      ∃ t : Γ(X, A.1), t ∈ nonZeroDivisors Γ(X, A.1) ∧ J.ideal A = Ideal.span {t} := by
    rintro A rfl
    refine ⟨(X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s, ?_, ?_⟩
    · have := V.2.isLocalization_basicOpen g
      exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g) Γ(X, X.basicOpen g) hs
    · rw [← J.map_ideal_basicOpen, hJV, Ideal.map_span, Set.image_singleton]
      rfl
  let W : U.affineOpens := (IsOpenImmersion.affineOpensEquiv f).symm ⟨X.affineBasicOpen g, hgle⟩
  have hW : (⟨f ''ᵁ W.1, IsAffineOpen.image_of_isOpenImmersion (show IsAffineOpen W.1 from W.2) f⟩ :
      X.affineOpens) = X.affineBasicOpen g :=
    congrArg Subtype.val ((IsOpenImmersion.affineOpensEquiv f).apply_symm_apply
      ⟨X.affineBasicOpen g, hgle⟩)
  obtain ⟨t, ht, hJt⟩ := key _ hW
  let E := (f.appIso W.1).commRingCatIsoToRingEquiv
  refine ⟨W, E t, ?_, ?_, ?_⟩
  · show f.base x ∈ (X.affineBasicOpen g).1
    exact hxg
  · rw [← MulEquivClass.map_nonZeroDivisors E]
    exact Submonoid.mem_map_of_mem _ ht
  · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, hJt]
    change Ideal.comap (E.symm : Γ(U, W.1) →+* Γ(X, f ''ᵁ W.1)) _ = _
    exact (Ideal.comap_symm (I := Ideal.span {t}) E).trans
      (by rw [Ideal.map_span, Set.image_singleton])

theorem isBlowup_restrict {X₂ X₁ : Scheme.{u}} {φ : X₁ ⟶ X₂} {I : X₂.IdealSheafData}
    (h : IsBlowup φ I) (W : X₂.Opens) : IsBlowup (φ ∣_ W) (I.comap W.ι) := by
  obtain ⟨hec, huniv⟩ := h
  have hpb := isPullback_morphismRestrict φ W
  refine ⟨?_, ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
    exact isBlowup_restrict_aux_ec _ hec
  · intro T g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨h₀, hh₀, hu⟩ := huniv T (g ≫ W.ι) hg
    refine ⟨hpb.lift g h₀ hh₀.symm, hpb.lift_fst _ _ _, fun y hy => ?_⟩
    have hy₀ : y ≫ (φ ⁻¹ᵁ W).ι = h₀ :=
      hu _ (show (y ≫ (φ ⁻¹ᵁ W).ι) ≫ φ = g ≫ W.ι by
        rw [Category.assoc, ← hpb.w, ← Category.assoc, hy])
    exact hpb.hom_ext (by rw [hy, hpb.lift_fst]) (by rw [hy₀, hpb.lift_snd])

theorem isBirationalMorphism_restrict {X₂ X₁ : Scheme.{u}} {φ : X₁ ⟶ X₂}
    (h : IsBirationalMorphism φ) (W : X₂.Opens) : IsBirationalMorphism (φ ∣_ W) := by
  obtain ⟨W₀, hd, hd', hiso⟩ := h
  refine ⟨W.ι ⁻¹ᵁ W₀, ?_, ?_, ?_⟩
  · exact hd.preimage W.ι.isOpenEmbedding.isOpenMap
  · have e : (φ ∣_ W).base ⁻¹' ((W.ι ⁻¹ᵁ W₀ : W.toScheme.Opens) : Set W.toScheme) =
        (φ ⁻¹ᵁ W).ι.base ⁻¹' (φ.base ⁻¹' (W₀ : Set X₂)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Scheme.Hom.mem_preimage]
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [e]
    exact hd'.preimage (φ ⁻¹ᵁ W).ι.isOpenEmbedding.isOpenMap
  · have h1 : IsIso (φ ∣_ W₀ ∣_ (W₀.ι ⁻¹ᵁ W)) :=
      IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hiso _
    have h2 := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictRestrict φ W₀ (W₀.ι ⁻¹ᵁ W))).mp h1
    have e : W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ W) = W.ι ''ᵁ (W.ι ⁻¹ᵁ W₀) := by
      simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    have h3 := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictEq φ e)).mp h2
    exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictRestrict φ W (W.ι ⁻¹ᵁ W₀))).mpr h3

theorem isStrictNormalCrossings_restrict_aux_mem {X : Scheme.{u}} (U : X.affineOpens) (Z : Closeds X)
    (s : Γ(X, U.1)) :
    s ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U ↔
      ∀ x ∈ U.1, x ∈ (Z : Set X) → x ∉ X.basicOpen s := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro H x hxU hxZ hxs
    obtain ⟨p, rfl⟩ : x ∈ Set.range U.2.fromSpec := by rw [U.2.range_fromSpec]; exact hxU
    have h1 : p ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen s := hxs
    rw [U.2.fromSpec_preimage_basicOpen] at h1
    exact (PrimeSpectrum.mem_basicOpen _ _).mp h1 (H p hxZ)
  · intro H p hp
    by_contra hs
    refine H (U.2.fromSpec p) (by have hr := Set.mem_range_self (f := U.2.fromSpec) p; rwa [U.2.range_fromSpec] at hr) hp ?_
    show p ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen s
    rw [U.2.fromSpec_preimage_basicOpen]
    exact hs

theorem isStrictNormalCrossings_restrict {X : Scheme.{u}} {D : Closeds X}
    (h : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal D)) (W : X.Opens) :
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds W.ι D)) := by
  intro y
  obtain ⟨hreg, U, hyU, n, f, J, hrsop, hid⟩ := h (W.ι y)
  let e : X.presheaf.stalk (W.ι y) ≃+* W.toScheme.presheaf.stalk y :=
    (asIso (W.ι.stalkMap y)).commRingCatIsoToRingEquiv
  obtain ⟨g, hgW, hyg⟩ := U.2.exists_basicOpen_le (V := W) ⟨W.ι y, y.2⟩ hyU
  let V : X.affineOpens := X.affineBasicOpen g
  have hVW : V.1 ≤ W.ι.opensRange := by rw [Scheme.Opens.opensRange_ι]; exact hgW
  let U' : W.toScheme.affineOpens := ⟨W.ι ⁻¹ᵁ V.1, V.2.preimage_of_isOpenImmersion W.ι hVW⟩
  have hyU' : y ∈ U'.1 := hyg
  have := W.ι.isIso_app V.1 hVW
  let r : Γ(X, U.1) ⟶ Γ(X, V.1) := X.presheaf.map (homOfLE (X.basicOpen_le g)).op
  let ψ := W.ι.app V.1
  have hψ : Function.Bijective ψ := ConcreteCategory.bijective_of_isIso ψ
  have hgerm : (fun i => W.toScheme.presheaf.germ U'.1 y hyU' (ψ (r (f i)))) =
      e ∘ (fun i => X.presheaf.germ U.1 (W.ι y) hyU (f i)) := by
    funext i
    show _ = W.ι.stalkMap y (X.presheaf.germ U.1 (W.ι y) hyU (f i))
    rw [← X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le g)) (W.ι y) hyg (f i),
      Scheme.Hom.germ_stalkMap_apply]
    rfl
  refine ⟨IsRegularLocalRing.of_ringEquiv e, U', hyU', n, fun i => ψ (r (f i)), J, ?_, ?_⟩
  · rw [hgerm]
    refine ⟨?_, ?_⟩
    · rw [Set.range_comp, ← Ideal.map_span e, hrsop.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    · rw [hrsop.2, ringKrullDim_eq_of_ringEquiv e]
  · have hV : (Scheme.IdealSheafData.vanishingIdeal D).ideal V = Ideal.span {∏ i ∈ J, r (f i)} := by
      rw [← (Scheme.IdealSheafData.vanishingIdeal D).map_ideal_basicOpen U g, hid, Ideal.map_span,
        Set.image_singleton, map_prod]
      rfl
    have key : ∀ s, ψ s ∈ (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds W.ι D)).ideal U' ↔
        s ∈ (Scheme.IdealSheafData.vanishingIdeal D).ideal V := by
      intro s
      rw [isStrictNormalCrossings_restrict_aux_mem, isStrictNormalCrossings_restrict_aux_mem,
        ← Scheme.preimage_basicOpen]
      constructor
      · intro H x hxV hxD hxs
        exact H ⟨x, hgW hxV⟩ hxV hxD hxs
      · intro H y' hy'V hy'D hy's
        exact H (W.ι y') hy'V hy'D hy's
    have hmap : (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds W.ι D)).ideal U' =
        ((Scheme.IdealSheafData.vanishingIdeal D).ideal V).map ψ.hom := by
      ext t
      obtain ⟨s, rfl⟩ := hψ.2 t
      rw [Ideal.mem_map_iff_of_surjective ψ.hom hψ.2, key]
      constructor
      · intro hs; exact ⟨s, hs, rfl⟩
      · rintro ⟨s', hs', he⟩
        rwa [← hψ.1 he]
    rw [hmap, hV]
    exact (Ideal.map_span _ _).trans (by rw [Set.image_singleton, map_prod])

theorem isStrictNormalCrossings_restrict_source {X₂ X₁ : Scheme.{u}} {φ : X₁ ⟶ X₂} {D : Closeds X₂}
    (h : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds φ D)))
    (W : X₂.Opens) :
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      (preimageCloseds (φ ∣_ W) (preimageCloseds W.ι D))) := by
  have e : preimageCloseds (φ ∣_ W) (preimageCloseds W.ι D) =
      preimageCloseds (φ ⁻¹ᵁ W).ι (preimageCloseds φ D) := by
    refine Closeds.ext (Set.ext fun x => ?_)
    show W.ι ((φ ∣_ W) x) ∈ (D : Set X₂) ↔ φ ((φ ⁻¹ᵁ W).ι x) ∈ (D : Set X₂)
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  rw [e]
  exact isStrictNormalCrossings_restrict h (φ ⁻¹ᵁ W)

theorem Hyps.restrict {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}} {s₂ : X₂ ⟶ Spec (CommRingCat.of k)}
    {φ : X₁ ⟶ X₂} {I : X₂.IdealSheafData} {D₂ : Closeds X₂} (h : Hyps s₂ φ I D₂) (W : X₂.Opens)
    (hW : IsClopen (W : Set X₂)) :
    Hyps (W.ι ≫ s₂) (φ ∣_ W) (I.comap W.ι) (preimageCloseds W.ι D₂) :=
  ⟨isSpaceOver_restrict h.space₂ W hW.isClosed, isRegular_restrict h.reg₂ W,
    isSpaceOver_restrict_source h.space₁ W hW.isClosed, isRegular_restrict h.reg₁ _,
    isBlowup_restrict h.blowup W, isBirationalMorphism_restrict h.birational W,
    isStrictNormalCrossings_restrict h.snc₂ W, isStrictNormalCrossings_restrict_source h.snc₁ W⟩

private theorem isEmpty_of_ncomp_eq_zero_finite {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} (h : IsSpaceOver s) : (irreducibleComponents X).Finite := by
  obtain ⟨-, -, hlft, hqc⟩ := h
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian X := {}
  exact finite_irreducibleComponents_of_isNoetherian

theorem isEmpty_of_ncomp_eq_zero {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}}
    {s₂ : X₂ ⟶ Spec (CommRingCat.of k)} {φ : X₁ ⟶ X₂} {I : X₂.IdealSheafData} {D₂ : Closeds X₂}
    (h : Hyps s₂ φ I D₂) (hn : ncomp X₂ ≤ 0) : IsEmpty X₂ := by
  have hfin := isEmpty_of_ncomp_eq_zero_finite h.space₂
  have h0 : (irreducibleComponents X₂) = ∅ :=
    (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hn)
  refine ⟨fun x => ?_⟩
  have hx := irreducibleComponent_mem_irreducibleComponents x
  rw [h0] at hx
  exact hx

private theorem isEmpty_or_isIntegral_or_split_eq_closure {X : Scheme.{u}} (hreg : IsRegular X)
    {x : X} {C : Set X} (hC : C ∈ irreducibleComponents X) (hx : x ∈ C) :
    C = closure (Set.range (X.fromSpecStalk x)) := by
  have := hreg x
  have := isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
  have hG : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (X.fromSpecStalk x).continuous.continuousOn
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  have hηG : η ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact hη.specializes hx
  have hsub : C ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    rw [← hη.def]
    exact closure_mono (Set.singleton_subset_iff.mpr hηG)
  exact subset_antisymm hsub (hC.2 hG.closure hsub)

private theorem isEmpty_or_isIntegral_or_split_eq {X : Scheme.{u}} (hreg : IsRegular X)
    {x : X} {C D : Set X} (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (hxC : x ∈ C) (hxD : x ∈ D) : C = D :=
  (isEmpty_or_isIntegral_or_split_eq_closure hreg hC hxC).trans
    (isEmpty_or_isIntegral_or_split_eq_closure hreg hD hxD).symm

private theorem isEmpty_or_isIntegral_or_split_isOpen {X : Scheme.{u}} (hreg : IsRegular X)
    (hfin : (irreducibleComponents X).Finite) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    IsOpen C := by
  have hcompl : C = (⋃ D ∈ irreducibleComponents X \ {C}, D)ᶜ := by
    ext y
    constructor
    · intro hy hU
      obtain ⟨D, hD, hyD⟩ := Set.mem_iUnion₂.mp hU
      exact hD.2 (Set.mem_singleton_iff.mpr (isEmpty_or_isIntegral_or_split_eq hreg hD.1 hC hyD hy))
    · intro hy
      by_contra hyC
      exact hy (Set.mem_iUnion₂.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y,
          fun e => hyC ((Set.mem_singleton_iff.mp e) ▸ mem_irreducibleComponent)⟩,
        mem_irreducibleComponent⟩)
  rw [hcompl]
  have hfinite := hfin.subset (Set.sdiff_subset (s := irreducibleComponents X) (t := {C}))
  exact (hfinite.isClosed_biUnion (by intro D hD; exact isClosed_of_mem_irreducibleComponents D hD.1)).isOpen_compl

private theorem isEmpty_or_isIntegral_or_split_ncard {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsOpenEmbedding f)
    (hfin : (irreducibleComponents X).Finite) :
    (irreducibleComponents Y).ncard ≤
      {t ∈ irreducibleComponents X | (t ∩ Set.range f).Nonempty}.ncard := by
  have hS : {t ∈ irreducibleComponents X | (t ∩ Set.range f).Nonempty}.Finite :=
    hfin.subset fun t ht => ht.1
  refine (Set.ncard_le_ncard (t := (fun t => f ⁻¹' t) ''
    {t ∈ irreducibleComponents X | (t ∩ Set.range f).Nonempty}) ?_ (hS.image _)).trans
    (Set.ncard_image_le hS)
  intro T hT
  obtain ⟨t, ht, hTt⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible (f '' T)
    (hT.1.image f hf.continuous.continuousOn)
  have hne : (t ∩ Set.range f).Nonempty := by
    obtain ⟨y, hy⟩ := hT.1.nonempty
    exact ⟨f y, hTt ⟨y, hy, rfl⟩, y, rfl⟩
  have hpre := preimage_mem_irreducibleComponents ht hf hne
  have hsub : T ⊆ f ⁻¹' t := fun y hy => hTt ⟨y, hy, rfl⟩
  exact ⟨t, ⟨ht, hne⟩, subset_antisymm (hT.2 hpre.1 hsub) hsub⟩

theorem isEmpty_or_isIntegral_or_split {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}}
    {s₂ : X₂ ⟶ Spec (CommRingCat.of k)} {φ : X₁ ⟶ X₂} {I : X₂.IdealSheafData} {D₂ : Closeds X₂}
    (h : Hyps s₂ φ I D₂) (n : ℕ) (hn : ncomp X₂ ≤ n + 1) :
    IsEmpty X₂ ∨ IsIntegral X₂ ∨ ∃ (W : X₂.Opens) (hW : IsClopen (W : Set X₂)),
      ncomp W.toScheme ≤ n ∧ ncomp (clopenCompl W hW).toScheme ≤ n := by
  have hfin := isEmpty_of_ncomp_eq_zero_finite h.space₂
  have hreg := h.reg₂
  have : IsReduced X₂ := h.space₂.1
  rcases isEmpty_or_nonempty X₂ with hE | ⟨⟨x⟩⟩
  · exact Or.inl hE
  right
  obtain ⟨C, hCx⟩ : ∃ C, C = irreducibleComponent x := ⟨_, rfl⟩
  have hC : C ∈ irreducibleComponents X₂ := hCx ▸ irreducibleComponent_mem_irreducibleComponents x
  by_cases hCu : C = Set.univ
  · left
    have : IrreducibleSpace X₂ := by
      rw [irreducibleSpace_def]
      have hirr := hC.1
      rw [hCu] at hirr
      exact hirr
    exact isIntegral_of_irreducibleSpace_of_isReduced X₂
  right
  have hCo := isEmpty_or_isIntegral_or_split_isOpen hreg hfin hC
  let W : X₂.Opens := ⟨C, hCo⟩
  have hW : IsClopen (W : Set X₂) := ⟨isClosed_of_mem_irreducibleComponents C hC, hCo⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ C := by
    by_contra hh
    exact hCu (Set.eq_univ_of_forall fun z => by_contra fun hz => hh ⟨z, hz⟩)
  have hD := irreducibleComponent_mem_irreducibleComponents y
  have hDC : C ≠ irreducibleComponent y := fun e => hy (e ▸ mem_irreducibleComponent)
  have two : 2 ≤ (irreducibleComponents X₂).ncard := by
    have hsub : ({C, irreducibleComponent y} : Set (Set X₂)) ⊆ irreducibleComponents X₂ := by
      intro t ht
      rcases ht with rfl | rfl
      · exact hC
      · exact hD
    rw [← Set.ncard_pair hDC]
    exact Set.ncard_le_ncard hsub hfin
  have hn' : (irreducibleComponents X₂).ncard ≤ n + 1 := hn
  refine ⟨W, hW, ?_, ?_⟩
  · refine (isEmpty_or_isIntegral_or_split_ncard W.ι.isOpenEmbedding hfin).trans ?_
    rw [Scheme.Opens.range_ι]
    have hsub : {t ∈ irreducibleComponents X₂ | (t ∩ (W : Set X₂)).Nonempty} ⊆ {C} := by
      rintro t ⟨ht, z, hzt, hzC⟩
      exact Set.mem_singleton_iff.mpr (isEmpty_or_isIntegral_or_split_eq hreg ht hC hzt hzC)
    refine (Set.ncard_le_ncard hsub (Set.finite_singleton C)).trans ?_
    rw [Set.ncard_singleton]
    omega
  · refine (isEmpty_or_isIntegral_or_split_ncard (clopenCompl W hW).ι.isOpenEmbedding hfin).trans ?_
    rw [Scheme.Opens.range_ι]
    have hsub : {t ∈ irreducibleComponents X₂ | (t ∩ (clopenCompl W hW : Set X₂)).Nonempty} ⊆
        irreducibleComponents X₂ \ {C} := by
      rintro t ⟨ht, z, hzt, hzC⟩
      refine ⟨ht, ?_⟩
      rintro rfl
      exact hzC hzt
    refine (Set.ncard_le_ncard hsub (hfin.subset fun t ht => ht.1)).trans ?_
    rw [Set.ncard_diff_singleton_of_mem hC]
    omega

theorem isWeakFactorisation_of_isEmpty {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}}
    {s₂ : X₂ ⟶ Spec (CommRingCat.of k)} {φ : X₁ ⟶ X₂} {I : X₂.IdealSheafData} {D₂ : Closeds X₂}
    (h : Hyps s₂ φ I D₂) [IsEmpty X₂] : IsWeakFactorisation φ I D₂ := by
  have : IsIso φ := isIso_of_isEmpty φ
  exact ⟨0, fun _ => X₁, fun _ => φ, ⟨Iso.refl _, Category.id_comp φ⟩, inferInstance,
    fun _ => h.reg₁, fun _ => ⟨I, Set.subset_union_right, h.blowup⟩, fun i => i.elim0⟩

def IsWFChain {X₂ A B : Scheme.{u}} (Z : Set X₂) (D₂ : Closeds X₂) (a : A ⟶ X₂) (b : B ⟶ X₂) : Prop :=
  ∃ (l : ℕ) (V : Fin (l + 1) → Scheme.{u}) (v : ∀ i, V i ⟶ X₂),
    (∃ e : V 0 ≅ A, e.hom ≫ a = v 0) ∧ (∃ e : V (Fin.last l) ≅ B, e.hom ≫ b = v (Fin.last l)) ∧
    (∀ i, IsRegular (V i)) ∧
    (∀ i, ∃ J : X₂.IdealSheafData, (J.support : Set X₂) ⊆ Z ∧ IsBlowup (v i) J) ∧
    ∀ i : Fin l,
      (∃ g : V i.succ ⟶ V i.castSucc, g ≫ v i.castSucc = v i.succ ∧
        IsStrictNormalCrossings
          (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (v i.castSucc) D₂)) ∧
        IsSNCCentreBlowup g (preimageCloseds (v i.castSucc) D₂) ((v i.castSucc).base ⁻¹' Zᶜ)) ∨
      (∃ g : V i.castSucc ⟶ V i.succ, g ≫ v i.succ = v i.castSucc ∧
        IsStrictNormalCrossings
          (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (v i.succ) D₂)) ∧
        IsSNCCentreBlowup g (preimageCloseds (v i.succ) D₂) ((v i.succ).base ⁻¹' Zᶜ))

private abbrev SchemeOver (X₂ : Scheme.{u}) : Type (u + 1) := Σ A : Scheme.{u}, A ⟶ X₂

private def IsWFChainStep {X₂ : Scheme.{u}} (Z : Set X₂) (D₂ : Closeds X₂)
    (p q : SchemeOver X₂) : Prop :=
  (∃ g : q.1 ⟶ p.1, g ≫ p.2 = q.2 ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds p.2 D₂)) ∧
      IsSNCCentreBlowup g (preimageCloseds p.2 D₂) (p.2.base ⁻¹' Zᶜ)) ∨
    (∃ g : p.1 ⟶ q.1, g ≫ q.2 = p.2 ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds q.2 D₂)) ∧
      IsSNCCentreBlowup g (preimageCloseds q.2 D₂) (q.2.base ⁻¹' Zᶜ))

private def IsWFChainSteps {X₂ : Scheme.{u}} (Z : Set X₂) (D₂ : Closeds X₂) {l : ℕ}
    (P : Fin (l + 1) → SchemeOver X₂) : Prop :=
  (∀ i, IsRegular (P i).1) ∧
    (∀ i, ∃ J : X₂.IdealSheafData, (J.support : Set X₂) ⊆ Z ∧ IsBlowup (P i).2 J) ∧
    ∀ i : Fin l, IsWFChainStep Z D₂ (P i.castSucc) (P i.succ)

private theorem isWFChain_iff_exists_isWFChainSteps {X₂ A B : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} {a : A ⟶ X₂}
    {b : B ⟶ X₂} :
    IsWFChain Z D₂ a b ↔ ∃ (l : ℕ) (P : Fin (l + 1) → SchemeOver X₂),
      (∃ e : (P 0).1 ≅ A, e.hom ≫ a = (P 0).2) ∧
      (∃ e : (P (Fin.last l)).1 ≅ B, e.hom ≫ b = (P (Fin.last l)).2) ∧ IsWFChainSteps Z D₂ P := by
  constructor
  · rintro ⟨l, V, v, h0, hl, hr, hb, hs⟩
    exact ⟨l, fun i => ⟨V i, v i⟩, h0, hl, hr, hb, hs⟩
  · rintro ⟨l, P, h0, hl, hr, hb, hs⟩
    exact ⟨l, fun i => (P i).1, fun i => (P i).2, h0, hl, hr, hb, hs⟩

private theorem isEffectiveCartier_comap_iso_hom {X Y : Scheme.{u}} (e : X ≅ Y)
    {L : Y.IdealSheafData} (h : IsEffectiveCartier L) : IsEffectiveCartier (L.comap e.hom) := by
  intro x
  obtain ⟨⟨W, hW⟩, f, hxW, hf, hL⟩ := h (e.hom.base x)
  have hV : IsAffineOpen (e.hom ⁻¹ᵁ W) := hW.preimage_of_isIso e.hom
  have hxV : x ∈ e.hom ⁻¹ᵁ W := hxW
  have heq : e.hom ''ᵁ (e.hom ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]
  generalize e.hom ⁻¹ᵁ W = V at hV hxV heq
  subst heq
  set φ := (e.hom.appIso V).inv.hom with hφ
  set ψ := (e.hom.appIso V).hom.hom with hψ
  have h1 : ∀ a, φ (ψ a) = a := fun a => by simp [φ, ψ]
  have h2 : ∀ a, ψ (φ a) = a := fun a => by simp [φ, ψ]
  refine ⟨⟨V, hV⟩, ψ f, hxV, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right] at hf ⊢
    intro z hz
    have : φ z * f = 0 := by rw [← h1 f, ← map_mul, hz, map_zero]
    rw [← h2 z, hf _ this, map_zero]
  · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change (L.ideal ⟨e.hom ''ᵁ V, hW⟩).comap φ = _
    rw [hL]
    apply le_antisymm
    · intro y hy
      rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hy
      obtain ⟨c, hc⟩ := hy
      rw [Ideal.mem_span_singleton']
      exact ⟨ψ c, by rw [← map_mul, hc, h2]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show φ (ψ f) ∈ Ideal.span {f}
      rw [h1]
      exact Ideal.mem_span_singleton_self f

private theorem isBlowup_iso_hom_comp {X X' Y : Scheme.{u}} (e : Y ≅ X') {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : IsBlowup π I) : IsBlowup (e.hom ≫ π) I := by
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact isEffectiveCartier_comap_iso_hom e h.1
  · obtain ⟨k, hk, hu⟩ := h.2 T g hg
    refine ⟨k ≫ e.inv, by simpa using hk, fun k' hk' => ?_⟩
    have := hu (k' ≫ e.hom) (by simpa using hk')
    rw [← this]
    simp

private theorem isBlowup_iso_hom_top {X Y : Scheme.{u}} (e : Y ≅ X) :
    IsBlowup e.hom (⊤ : X.IdealSheafData) := by
  have h : IsBlowup (𝟙 X) (⊤ : X.IdealSheafData) := by
    refine ⟨?_, fun T g _ => ⟨g, Category.comp_id g, fun k hk => by simpa using hk⟩⟩
    rw [Scheme.IdealSheafData.comap_top]
    intro x
    obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨⟨W, hW⟩, 1, hxW, one_mem _, by simp [Scheme.IdealSheafData.ideal_top]⟩
  simpa using isBlowup_iso_hom_comp e h

private theorem exists_iso_over_of_common_iso_over {X₂ B : Scheme.{u}} {b : B ⟶ X₂} {p q : SchemeOver X₂}
    (hp : ∃ e : p.1 ≅ B, e.hom ≫ b = p.2) (hq : ∃ e : q.1 ≅ B, e.hom ≫ b = q.2) :
    ∃ ψ : q.1 ≅ p.1, ψ.hom ≫ p.2 = q.2 := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨f, hf⟩ := hq
  exact ⟨f ≪≫ e.symm, by simp [← he, ← hf]⟩

private theorem exists_iso_over_of_iso_over_comp {X₂ A : Scheme.{u}} {a : A ⟶ X₂} {p q : SchemeOver X₂}
    (hp : ∃ e : p.1 ≅ A, e.hom ≫ a = p.2) (ψ : q.1 ≅ p.1) (hψ : ψ.hom ≫ p.2 = q.2) :
    ∃ e : q.1 ≅ A, e.hom ≫ a = q.2 := by
  obtain ⟨e, he⟩ := hp
  exact ⟨ψ ≪≫ e, by simp [he, hψ]⟩

private theorem isWFChainStep_of_iso_left {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂}
    {p p' q : SchemeOver X₂} (ψ : p'.1 ≅ p.1) (hψ : ψ.hom ≫ p.2 = p'.2)
    (h : ∃ g : p'.1 ⟶ q.1, g ≫ q.2 = p'.2 ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds q.2 D₂)) ∧
      IsSNCCentreBlowup g (preimageCloseds q.2 D₂) (q.2.base ⁻¹' Zᶜ)) :
    IsWFChainStep Z D₂ p q := by
  obtain ⟨g, hg, hs, K, hK, hc, hd⟩ := h
  refine Or.inr ⟨ψ.inv ≫ g, ?_, hs, K, isBlowup_iso_hom_comp ψ.symm hK, hc, hd⟩
  rw [Category.assoc, hg, ← hψ, Iso.inv_hom_id_assoc]

private theorem isWFChainStep_of_iso_right {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂}
    {p q q' : SchemeOver X₂} (ψ : q'.1 ≅ q.1) (hψ : ψ.hom ≫ q.2 = q'.2)
    (h : ∃ g : q.1 ⟶ p.1, g ≫ p.2 = q.2 ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds p.2 D₂)) ∧
      IsSNCCentreBlowup g (preimageCloseds p.2 D₂) (p.2.base ⁻¹' Zᶜ)) :
    IsWFChainStep Z D₂ p q' := by
  obtain ⟨g, hg, hs, K, hK, hc, hd⟩ := h
  refine Or.inl ⟨ψ.hom ≫ g, ?_, hs, K, isBlowup_iso_hom_comp ψ hK, hc, hd⟩
  rw [Category.assoc, hg, hψ]

private theorem isWFChainStep_of_iso {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂}
    {p q : SchemeOver X₂} (ψ : q.1 ≅ p.1) (hψ : ψ.hom ≫ p.2 = q.2)
    (hs : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds p.2 D₂))) :
    IsWFChainStep Z D₂ p q :=
  Or.inl ⟨ψ.hom, hψ, hs, ⊤, isBlowup_iso_hom_top ψ,
    fun y hy => by simp [Scheme.IdealSheafData.support_top] at hy,
    by simp [Scheme.IdealSheafData.support_top]⟩

private theorem isWFChainSteps_castSucc {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} {m : ℕ}
    {P : Fin (m + 1 + 1) → SchemeOver X₂} (h : IsWFChainSteps Z D₂ P) :
    IsWFChainSteps Z D₂ (fun j : Fin (m + 1) => P j.castSucc) :=
  ⟨fun _ => h.1 _, fun _ => h.2.1 _, fun j => h.2.2 j.castSucc⟩

private theorem isWFChainSteps_succ {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} {n : ℕ}
    {Q : Fin (n + 1 + 1) → SchemeOver X₂} (h : IsWFChainSteps Z D₂ Q) :
    IsWFChainSteps Z D₂ (fun j : Fin (n + 1) => Q j.succ) :=
  ⟨fun _ => h.1 _, fun _ => h.2.1 _, fun j => h.2.2 j.succ⟩

private theorem exists_isWFChainSteps_append {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} {m n : ℕ}
    {P : Fin (m + 1) → SchemeOver X₂} {Q : Fin (n + 1) → SchemeOver X₂}
    (hP : IsWFChainSteps Z D₂ P) (hQ : IsWFChainSteps Z D₂ Q)
    (hPQ : IsWFChainStep Z D₂ (P (Fin.last m)) (Q 0)) :
    ∃ R : Fin (m + n + 1 + 1) → SchemeOver X₂,
      R 0 = P 0 ∧ R (Fin.last _) = Q (Fin.last n) ∧ IsWFChainSteps Z D₂ R := by
  obtain ⟨hPr, hPb, hPs⟩ := hP
  obtain ⟨hQr, hQb, hQs⟩ := hQ
  have hP' : ∀ (j k : ℕ) (hj : j < m + 1) (hk : k < m + 1), k = j + 1 →
      IsWFChainStep Z D₂ (P ⟨j, hj⟩) (P ⟨k, hk⟩) := by
    intro j k hj hk hkj
    subst hkj
    exact hPs ⟨j, by omega⟩
  have hQ' : ∀ (j k : ℕ) (hj : j < n + 1) (hk : k < n + 1), k = j + 1 →
      IsWFChainStep Z D₂ (Q ⟨j, hj⟩) (Q ⟨k, hk⟩) := by
    intro j k hj hk hkj
    subst hkj
    exact hQs ⟨j, by omega⟩
  have hPQ' : ∀ (j k : ℕ) (hj : j < m + 1) (hk : k < n + 1), j = m → k = 0 →
      IsWFChainStep Z D₂ (P ⟨j, hj⟩) (Q ⟨k, hk⟩) := by
    intro j k hj hk hjm hk0
    subst hjm hk0
    have e0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
    rw [e0]
    exact hPQ
  refine ⟨fun i => if h : (i : ℕ) ≤ m then P ⟨i, by omega⟩ else Q ⟨i - (m + 1), by omega⟩,
    ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · dsimp only
    rw [dif_pos (by simp)]
    congr 1
  · dsimp only
    rw [dif_neg (by simp)]
    congr 1
    ext
    simp
  · dsimp only
    split_ifs
    · exact hPr _
    · exact hQr _
  · dsimp only
    by_cases h : (i : ℕ) ≤ m
    · rw [dif_pos h]
      exact hPb _
    · rw [dif_neg h]
      exact hQb _
  · dsimp only
    split_ifs with h1 h2 h2
    · exact hP' _ _ _ _ (by simp)
    · exact hPQ' _ _ _ _ (by simp at h1 h2 ⊢; omega) (by simp at h1 h2 ⊢; omega)
    · exfalso
      simp at h1 h2
      omega
    · exact hQ' _ _ _ _ (by simp at h1 ⊢; omega)

theorem isWeakFactorisation_iff_isWFChain {X₁ X₂ : Scheme.{u}} (φ : X₁ ⟶ X₂) (I : X₂.IdealSheafData)
    (D₂ : Closeds X₂) :
    IsWeakFactorisation φ I D₂ ↔ IsWFChain ((D₂ : Set X₂) ∪ I.support) D₂ φ (𝟙 X₂) := by
  constructor
  · rintro ⟨l, V, v, h0, hl, hr, hb, hs⟩
    exact ⟨l, V, v, h0, ⟨asIso (v (Fin.last l)), Category.comp_id _⟩, hr, hb, hs⟩
  · rintro ⟨l, V, v, h0, ⟨e, he⟩, hr, hb, hs⟩
    refine ⟨l, V, v, h0, ?_, hr, hb, hs⟩
    rw [← he, Category.comp_id]
    infer_instance

theorem IsWFChain.trans {X₂ A B C : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} {a : A ⟶ X₂}
    {b : B ⟶ X₂} {c : C ⟶ X₂} (h₁ : IsWFChain Z D₂ a b) (h₂ : IsWFChain Z D₂ b c) :
    IsWFChain Z D₂ a c := by
  rw [isWFChain_iff_exists_isWFChainSteps] at h₁ h₂ ⊢
  obtain ⟨m, P, hPa, hPb, hP⟩ := h₁
  obtain ⟨n, Q, hQb, hQc, hQ⟩ := h₂
  rcases m with _ | m
  · rw [Fin.last_zero] at hPb
    obtain ⟨ψ, hψ⟩ := exists_iso_over_of_common_iso_over hPb hQb
    exact ⟨n, Q, exists_iso_over_of_iso_over_comp hPa ψ hψ, hQc, hQ⟩
  rcases n with _ | n
  · rw [Fin.last_zero] at hQc
    obtain ⟨ψ, hψ⟩ := exists_iso_over_of_common_iso_over hQb hPb
    exact ⟨m + 1, P, hPa, exists_iso_over_of_iso_over_comp hQc ψ hψ, hP⟩
  obtain ⟨ψ, hψ⟩ := exists_iso_over_of_common_iso_over hPb hQb
  have hq0 := hQ.2.2 0
  rw [Fin.castSucc_zero] at hq0
  rcases hq0 with hq0 | hq0
  · 
    rcases hP.2.2 (Fin.last m) with hpl | hpl
    · 
      obtain ⟨R, hR0, hRl, hR⟩ := exists_isWFChainSteps_append (isWFChainSteps_castSucc hP) hQ
        (isWFChainStep_of_iso_right ψ hψ hpl)
      refine ⟨_, R, ?_, ?_, hR⟩
      · rw [hR0, Fin.castSucc_zero]
        exact hPa
      · rw [hRl]
        exact hQc
    · 
      obtain ⟨-, -, hs, -⟩ := hpl
      obtain ⟨R, hR0, hRl, hR⟩ := exists_isWFChainSteps_append hP hQ (isWFChainStep_of_iso ψ hψ hs)
      refine ⟨_, R, ?_, ?_, hR⟩
      · rw [hR0]
        exact hPa
      · rw [hRl]
        exact hQc
  · 
    obtain ⟨R, hR0, hRl, hR⟩ := exists_isWFChainSteps_append hP (isWFChainSteps_succ hQ)
      (isWFChainStep_of_iso_left ψ hψ hq0)
    refine ⟨_, R, ?_, ?_, hR⟩
    · rw [hR0]
      exact hPa
    · rw [hRl]
      exact hQc

theorem IsWFChain.of_iso {X₂ A B A' B' : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} {a : A ⟶ X₂}
    {b : B ⟶ X₂} (h : IsWFChain Z D₂ a b) (e : A' ≅ A) (f : B' ≅ B) :
    IsWFChain Z D₂ (e.hom ≫ a) (f.hom ≫ b) := by
  obtain ⟨l, V, v, ⟨e₀, he₀⟩, ⟨eₗ, heₗ⟩, hr, hb, hs⟩ := h
  exact ⟨l, V, v, ⟨e₀ ≪≫ e.symm, by simp [he₀]⟩, ⟨eₗ ≪≫ f.symm, by simp [heₗ]⟩, hr, hb, hs⟩

section

open Scheme.IdealSheafData

private theorem comap_map_of_isOpenImmersion {A Y : Scheme.{u}} (g : A ⟶ Y) [IsOpenImmersion g]
    [QuasiCompact g] (I : A.IdealSheafData) : (I.map g).comap g = I := by
  ext U : 2
  rw [ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.map,
    ← Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (I.subschemeι ≫ g) I.subschemeι (𝟙 _) g
      (IsPullback.of_vert_isIso_mono ⟨by simp⟩) U, ker_subschemeι]

private theorem comap_inf_of_isOpenImmersion {A Y : Scheme.{u}} (g : A ⟶ Y) [IsOpenImmersion g]
    (I J : Y.IdealSheafData) : (I ⊓ J).comap g = I.comap g ⊓ J.comap g := by
  ext U : 2
  simp only [ideal_comap_of_isOpenImmersion, ideal_inf, Pi.inf_apply, Ideal.comap_inf]

private theorem comap_inl_map_inr_eq_top {P Q : Scheme.{u}} (J : Q.IdealSheafData) :
    (J.map (coprod.inr : Q ⟶ P ⨿ Q)).comap (coprod.inl : P ⟶ P ⨿ Q) = ⊤ := by
  refine _root_.Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ fun x hx => ?_
  have h1 : ((J.map (coprod.inr : Q ⟶ P ⨿ Q)).support : Set ↑(P ⨿ Q)) ⊆
      Set.range (coprod.inr : Q ⟶ P ⨿ Q) := by
    rw [support_map, TopologicalSpace.Closeds.coe_closure]
    exact closure_minimal (Set.image_subset_range _ _) (_root_.Desingularization.Blowup.isClosed_range_coprod_inr P Q)
  have h2 := h1 hx
  rw [_root_.Desingularization.Blowup.range_coprod_inr_eq_compl] at h2
  exact h2 ⟨x, rfl⟩

private theorem comap_inr_map_inl_eq_top {P Q : Scheme.{u}} (J : P.IdealSheafData) :
    (J.map (coprod.inl : P ⟶ P ⨿ Q)).comap (coprod.inr : Q ⟶ P ⨿ Q) = ⊤ := by
  refine _root_.Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ fun x hx => ?_
  have h1 : ((J.map (coprod.inl : P ⟶ P ⨿ Q)).support : Set ↑(P ⨿ Q)) ⊆
      Set.range (coprod.inl : P ⟶ P ⨿ Q) := by
    rw [support_map, TopologicalSpace.Closeds.coe_closure]
    exact closure_minimal (Set.image_subset_range _ _) (_root_.Desingularization.Blowup.isClosed_range_coprod_inl P Q)
  have h2 : (coprod.inr : Q ⟶ P ⨿ Q) x ∈ Set.range (coprod.inr : Q ⟶ P ⨿ Q) := ⟨x, rfl⟩
  rw [_root_.Desingularization.Blowup.range_coprod_inr_eq_compl] at h2
  exact h2 (h1 hx)

private noncomputable def coprodIdealSheaf {P Q : Scheme.{u}} (J₁ : P.IdealSheafData)
    (J₂ : Q.IdealSheafData) : (P ⨿ Q).IdealSheafData :=
  J₁.map coprod.inl ⊓ J₂.map coprod.inr

private theorem coprodIdealSheaf_comap_inl {P Q : Scheme.{u}} (J₁ : P.IdealSheafData)
    (J₂ : Q.IdealSheafData) : (coprodIdealSheaf J₁ J₂).comap coprod.inl = J₁ := by
  rw [coprodIdealSheaf, comap_inf_of_isOpenImmersion, comap_map_of_isOpenImmersion,
    comap_inl_map_inr_eq_top, inf_top_eq]

private theorem coprodIdealSheaf_comap_inr {P Q : Scheme.{u}} (J₁ : P.IdealSheafData)
    (J₂ : Q.IdealSheafData) : (coprodIdealSheaf J₁ J₂).comap coprod.inr = J₂ := by
  rw [coprodIdealSheaf, comap_inf_of_isOpenImmersion, comap_map_of_isOpenImmersion,
    comap_inr_map_inl_eq_top, top_inf_eq]

private theorem mem_support_coprodIdealSheaf {P Q : Scheme.{u}} (J₁ : P.IdealSheafData)
    (J₂ : Q.IdealSheafData) {y : ↑(P ⨿ Q)}
    (hy : y ∈ ((coprodIdealSheaf J₁ J₂).support : Set ↑(P ⨿ Q))) :
    (∃ x ∈ (J₁.support : Set P), (coprod.inl : P ⟶ P ⨿ Q) x = y) ∨
      (∃ x ∈ (J₂.support : Set Q), (coprod.inr : Q ⟶ P ⨿ Q) x = y) := by
  have h1 : J₁.map coprod.inl * J₂.map coprod.inr ≤ coprodIdealSheaf J₁ J₂ := by
    intro U
    rw [ideal_mul]
    exact Ideal.mul_le_inf
  have h2 : y ∈ ((J₁.map coprod.inl * J₂.map coprod.inr).support : Set ↑(P ⨿ Q)) :=
    support_antitone h1 hy
  rw [support_mul, TopologicalSpace.Closeds.coe_sup, support_map, support_map,
    TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_closure,
    ((coprod.inl : P ⟶ P ⨿ Q).isClosedEmbedding.isClosedMap _ J₁.support.isClosed).closure_eq,
    ((coprod.inr : Q ⟶ P ⨿ Q).isClosedEmbedding.isClosedMap _ J₂.support.isClosed).closure_eq]
    at h2
  rcases h2 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩

private theorem isBlowup_coprod_map {P Q P' Q' : Scheme.{u}} {π₁ : P' ⟶ P} {π₂ : Q' ⟶ Q}
    {J₁ : P.IdealSheafData} {J₂ : Q.IdealSheafData} (h₁ : IsBlowup π₁ J₁) (h₂ : IsBlowup π₂ J₂) :
    IsBlowup (coprod.map π₁ π₂) (coprodIdealSheaf J₁ J₂) :=
  _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.coprod (by rw [coprodIdealSheaf_comap_inl]; exact h₁)
    (by rw [coprodIdealSheaf_comap_inr]; exact h₂)

private theorem isRegularLocalRing_stalk_of_isOpenImmersion {A Y : Scheme.{u}} (f : A ⟶ Y) [IsOpenImmersion f] (a : A)
    (h : IsRegularLocalRing (A.presheaf.stalk a)) : IsRegularLocalRing (Y.presheaf.stalk (f a)) :=
  haveI := h
  IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv.symm

private theorem isRegular_coprod {P Q : Scheme.{u}} (hP : IsRegular P)
    (hQ : IsRegular Q) : IsRegular (P ⨿ Q) := by
  intro x
  by_cases hx : x ∈ Set.range (coprod.inl : P ⟶ P ⨿ Q)
  · obtain ⟨p, rfl⟩ := hx
    exact isRegularLocalRing_stalk_of_isOpenImmersion _ p (hP p)
  · rw [← Set.mem_compl_iff, ← _root_.Desingularization.Blowup.range_coprod_inr_eq_compl] at hx
    obtain ⟨q, rfl⟩ := hx
    exact isRegularLocalRing_stalk_of_isOpenImmersion _ q (hQ q)

private theorem ideal_image_eq_span_of_comap {A Y : Scheme.{u}} (f : A ⟶ Y) [IsOpenImmersion f]
    (E : Y.IdealSheafData) (U : A.affineOpens) (S : Set Γ(A, U.1))
    (h : (E.comap f).ideal U = Ideal.span S) :
    E.ideal ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩ =
      Ideal.span ((f.appIso U.1).inv.hom '' S) := by
  rw [ideal_comap_of_isOpenImmersion] at h
  rw [← Ideal.map_span, ← h, Ideal.map_comap_of_surjective]
  exact (ConcreteCategory.bijective_of_isIso (f.appIso U.1).inv).2

private theorem stalkMap_germ_appIso_inv {A Y : Scheme.{u}} (f : A ⟶ Y) [IsOpenImmersion f]
    (U : A.Opens) (a : A) (ha : a ∈ U) (s : Γ(A, U)) :
    (f.stalkMap a).hom (Y.presheaf.germ (f ''ᵁ U) (f a) (by rw [← SetLike.mem_coe, Scheme.Hom.coe_image]; exact Set.mem_image_of_mem f ha)
      ((f.appIso U).inv.hom s)) = A.presheaf.germ U a ha s := by
  have h2 : (f.app (f ''ᵁ U)).hom ((f.appIso U).inv.hom s) =
      (A.presheaf.map (eqToHom (Scheme.Hom.preimage_image_eq f U)).op).hom s := by
    rw [← Scheme.Hom.appIso_inv_app]
    rfl
  rw [Scheme.Hom.germ_stalkMap_apply]
  erw [h2, TopCat.Presheaf.germ_res_apply]

private theorem isRegularSystemOfParameters_map_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R]
    [IsLocalRing R'] (e : R ≃+* R') {n : ℕ} {x : Fin n → R}
    (h : IsRegularSystemOfParameters R n x) :
    IsRegularSystemOfParameters R' n (fun i => e (x i)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hr : Set.range (fun i => e (x i)) = e '' Set.range x := Set.range_comp e x
    rw [hr, ← Ideal.map_span, h1]
    ext y
    rw [Ideal.mem_map_of_equiv]
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact fun hu => hz ((isUnit_map_iff e z).mp hu)
    · intro hy
      refine ⟨e.symm y, fun hu => hy ?_, e.apply_symm_apply y⟩
      have := (isUnit_map_iff e (e.symm y)).mpr hu
      rwa [e.apply_symm_apply] at this
  · rw [h2, ringKrullDim_eq_of_ringEquiv e]

private theorem isRegularSystemOfParameters_germ_of_isOpenImmersion {A Y : Scheme.{u}} (f : A ⟶ Y) [IsOpenImmersion f]
    (U : A.Opens) (a : A) (ha : a ∈ U) (hfa : f a ∈ f ''ᵁ U) {n : ℕ} (s : Fin n → Γ(A, U))
    (h : IsRegularSystemOfParameters (A.presheaf.stalk a) n
      (fun i => A.presheaf.germ U a ha (s i))) :
    IsRegularSystemOfParameters (Y.presheaf.stalk (f a)) n
      (fun i => Y.presheaf.germ (f ''ᵁ U) (f a) hfa ((f.appIso U).inv.hom (s i))) := by
  let ψ : A.presheaf.stalk a ≃+* Y.presheaf.stalk (f a) :=
    (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv.symm
  have key : ∀ i, ψ (A.presheaf.germ U a ha (s i)) =
      Y.presheaf.germ (f ''ᵁ U) (f a) hfa ((f.appIso U).inv.hom (s i)) := by
    intro i
    apply ψ.symm.injective
    rw [RingEquiv.symm_apply_apply]
    exact (stalkMap_germ_appIso_inv f U a ha (s i)).symm
  have := isRegularSystemOfParameters_map_ringEquiv ψ h
  simp only [key] at this
  exact this

private theorem hasSNCWithAt_of_isOpenImmersion {A Y : Scheme.{u}} (f : A ⟶ Y) [IsOpenImmersion f]
    (E K : Y.IdealSheafData) (a : A) (h : HasSNCWithAt (E.comap f) (K.comap f) a) :
    HasSNCWithAt E K (f a) := by
  obtain ⟨hr, U, ha, n, s, J₁, J₂, hrs, hE, hK⟩ := h
  have hfa : f a ∈ f ''ᵁ U.1 := by rw [← SetLike.mem_coe, Scheme.Hom.coe_image]; exact Set.mem_image_of_mem f ha
  refine ⟨isRegularLocalRing_stalk_of_isOpenImmersion f a hr, ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩, hfa, n,
    fun i => (f.appIso U.1).inv.hom (s i), J₁, J₂,
    isRegularSystemOfParameters_germ_of_isOpenImmersion f U.1 a ha hfa s hrs, ?_, ?_⟩
  · rw [ideal_image_eq_span_of_comap f E U _ hE, Set.image_singleton, map_prod]
  · rw [ideal_image_eq_span_of_comap f K U _ hK, ← Set.image_comp]
    rfl

private theorem isStrictNormalCrossingsAt_of_isOpenImmersion {A Y : Scheme.{u}} (f : A ⟶ Y) [IsOpenImmersion f]
    (E : Y.IdealSheafData) (a : A) (h : IsStrictNormalCrossingsAt (E.comap f) a) :
    IsStrictNormalCrossingsAt E (f a) := by
  obtain ⟨hr, U, ha, n, s, J, hrs, hE⟩ := h
  have hfa : f a ∈ f ''ᵁ U.1 := by rw [← SetLike.mem_coe, Scheme.Hom.coe_image]; exact Set.mem_image_of_mem f ha
  refine ⟨isRegularLocalRing_stalk_of_isOpenImmersion f a hr, ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩, hfa, n,
    fun i => (f.appIso U.1).inv.hom (s i), J,
    isRegularSystemOfParameters_germ_of_isOpenImmersion f U.1 a ha hfa s hrs, ?_⟩
  rw [ideal_image_eq_span_of_comap f E U _ hE, Set.image_singleton, map_prod]

private theorem preimageCloseds_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (D : TopologicalSpace.Closeds Z) :
    preimageCloseds (f ≫ g) D = preimageCloseds f (preimageCloseds g D) := by
  ext x
  simp [preimageCloseds]

private theorem comap_vanishingIdeal_of_isOpenImmersion {A Y : Scheme.{u}} (f : A ⟶ Y)
    [IsOpenImmersion f] (D : TopologicalSpace.Closeds Y) :
    (vanishingIdeal D).comap f = vanishingIdeal (preimageCloseds f D) := by
  have hrad : (vanishingIdeal D).radical = vanishingIdeal D := by
    have hs : (vanishingIdeal D).support = D := by
      ext1
      exact coe_support_vanishingIdeal D
    rw [← vanishingIdeal_support, hs]
  have h1 : ((vanishingIdeal D).comap f).radical = (vanishingIdeal D).comap f := by
    ext U : 2
    rw [radical_ideal, ideal_comap_of_isOpenImmersion, ← Ideal.comap_radical, ← radical_ideal,
      hrad]
  rw [← h1, ← vanishingIdeal_support]
  congr 1
  ext1
  simp [preimageCloseds, coe_support_vanishingIdeal]

end

section

open Scheme.IdealSheafData

private theorem isCompl_of_disjoint_of_union_eq_univ {X₂ : Scheme.{u}} (W W' : X₂.Opens)
    (hd : Disjoint (W : Set X₂) (W' : Set X₂)) (hu : (W : Set X₂) ∪ W' = Set.univ) :
    IsCompl W W' := by
  constructor
  · intro U h1 h2 y hy
    exact (Set.disjoint_left.mp hd (h1 hy) (h2 hy)).elim
  · intro U h1 h2 y _
    have : y ∈ (W : Set X₂) ∪ W' := hu ▸ Set.mem_univ y
    rcases this with h | h
    · exact h1 h
    · exact h2 h

private theorem exists_isBlowup_coprod_desc {X₂ : Scheme.{u}} {Z : Set X₂} (W W' : X₂.Opens)
    (hc : IsCompl W W') {P T : Scheme.{u}} (p : P ⟶ W.toScheme) (t : T ⟶ W'.toScheme)
    (J : W.toScheme.IdealSheafData) (J' : W'.toScheme.IdealSheafData)
    (hJs : (J.support : Set W.toScheme) ⊆ W.ι.base ⁻¹' Z)
    (hJ's : (J'.support : Set W'.toScheme) ⊆ W'.ι.base ⁻¹' Z)
    (hp : IsBlowup p J) (ht : IsBlowup t J') :
    ∃ K : X₂.IdealSheafData, (K.support : Set X₂) ⊆ Z ∧
      IsBlowup (coprod.desc (p ≫ W.ι) (t ≫ W'.ι)) K := by
  have := _root_.Desingularization.Blowup.isIso_coprod_desc_opensι W W' hc
  have hfac : coprod.desc (p ≫ W.ι) (t ≫ W'.ι) = coprod.map p t ≫ coprod.desc W.ι W'.ι := by
    ext <;> simp
  refine ⟨(coprodIdealSheaf J J').comap (inv (coprod.desc W.ι W'.ι)), ?_, ?_⟩
  · intro y hy
    have hy2 : (inv (coprod.desc W.ι W'.ι)) y ∈
        ((coprodIdealSheaf J J').support : Set _) := by
      simpa [support_comap] using hy
    have hy' : y = (coprod.desc W.ι W'.ι) ((inv (coprod.desc W.ι W'.ι)) y) := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    rcases mem_support_coprodIdealSheaf J J' hy2 with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
    · rw [hy', ← hxe, ← Scheme.Hom.comp_apply, coprod.inl_desc]
      exact hJs hx
    · rw [hy', ← hxe, ← Scheme.Hom.comp_apply, coprod.inr_desc]
      exact hJ's hx
  · rw [hfac]
    apply _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.comp_isIso
    rw [← comap_comp, IsIso.hom_inv_id, comap_id]
    exact isBlowup_coprod_map hp ht

private theorem isStrictNormalCrossings_coprod_desc {X₂ : Scheme.{u}} {D₂ : Closeds X₂} (W W' : X₂.Opens)
    {Q T : Scheme.{u}} (q : Q ⟶ W.toScheme) (t : T ⟶ W'.toScheme)
    (hQ : IsStrictNormalCrossings
      (vanishingIdeal (preimageCloseds q (preimageCloseds W.ι D₂))))
    (hT : IsStrictNormalCrossings (vanishingIdeal (preimageCloseds (t ≫ W'.ι) D₂))) :
    IsStrictNormalCrossings
      (vanishingIdeal (preimageCloseds (coprod.desc (q ≫ W.ι) (t ≫ W'.ι)) D₂)) := by
  intro y
  by_cases hy : y ∈ Set.range (coprod.inl : Q ⟶ Q ⨿ T)
  · obtain ⟨x, rfl⟩ := hy
    apply isStrictNormalCrossingsAt_of_isOpenImmersion
    rw [comap_vanishingIdeal_of_isOpenImmersion, ← preimageCloseds_comp, coprod.inl_desc,
      preimageCloseds_comp]
    exact hQ x
  · rw [← Set.mem_compl_iff, ← _root_.Desingularization.Blowup.range_coprod_inr_eq_compl] at hy
    obtain ⟨x, rfl⟩ := hy
    apply isStrictNormalCrossingsAt_of_isOpenImmersion
    rw [comap_vanishingIdeal_of_isOpenImmersion, ← preimageCloseds_comp, coprod.inr_desc]
    exact hT x

private theorem coprod_map_id_isSNCCentreBlowup {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂}
    (W W' : X₂.Opens) {P Q T : Scheme.{u}} (p : P ⟶ W.toScheme) (q : Q ⟶ W.toScheme)
    (t : T ⟶ W'.toScheme)
    (hTD : IsStrictNormalCrossings (vanishingIdeal (preimageCloseds (t ≫ W'.ι) D₂)))
    (g : P ⟶ Q) (hg : g ≫ q = p)
    (hs : IsStrictNormalCrossings (vanishingIdeal (preimageCloseds q (preimageCloseds W.ι D₂))))
    (hb : IsSNCCentreBlowup g (preimageCloseds q (preimageCloseds W.ι D₂))
      (q.base ⁻¹' (W.ι.base ⁻¹' Z)ᶜ)) :
    coprod.map g (𝟙 T) ≫ coprod.desc (q ≫ W.ι) (t ≫ W'.ι) = coprod.desc (p ≫ W.ι) (t ≫ W'.ι) ∧
      IsStrictNormalCrossings
        (vanishingIdeal (preimageCloseds (coprod.desc (q ≫ W.ι) (t ≫ W'.ι)) D₂)) ∧
      IsSNCCentreBlowup (coprod.map g (𝟙 T))
        (preimageCloseds (coprod.desc (q ≫ W.ι) (t ≫ W'.ι)) D₂)
        ((coprod.desc (q ≫ W.ι) (t ≫ W'.ι)).base ⁻¹' Zᶜ) := by
  obtain ⟨K, hK, hKc, hKd⟩ := hb
  refine ⟨by ext <;> simp [reassoc_of% hg], isStrictNormalCrossings_coprod_desc W W' q t hs hTD,
    coprodIdealSheaf K ⊤, isBlowup_coprod_map hK (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_id_top T), ?_, ?_⟩
  · intro y hy
    rcases mem_support_coprodIdealSheaf K ⊤ hy with ⟨x, hx, rfl⟩ | ⟨x, hx, -⟩
    · apply hasSNCWithAt_of_isOpenImmersion
      rw [coprodIdealSheaf_comap_inl, comap_vanishingIdeal_of_isOpenImmersion,
        ← preimageCloseds_comp, coprod.inl_desc, preimageCloseds_comp]
      exact hKc x hx
    · simp [support_top] at hx
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hy
    rcases mem_support_coprodIdealSheaf K ⊤ hy with ⟨x, hx, rfl⟩ | ⟨x, hx, -⟩
    · by_contra hz
      have hx2 : x ∈ (K.support : Set Q) ∩ q.base ⁻¹' (W.ι.base ⁻¹' Z)ᶜ := by
        refine ⟨hx, ?_⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        rw [← Scheme.Hom.comp_apply, coprod.inl_desc, Scheme.Hom.comp_apply] at hz
        exact hz
      rw [hKd] at hx2
      exact hx2
    · simp [support_top] at hx

end

theorem IsWFChain.glue {X₂ : Scheme.{u}} {Z : Set X₂} {D₂ : Closeds X₂} (W W' : X₂.Opens)
    (hd : Disjoint (W : Set X₂) (W' : Set X₂)) (hu : (W : Set X₂) ∪ W' = Set.univ)
    {A B T : Scheme.{u}} {a : A ⟶ W.toScheme} {b : B ⟶ W.toScheme} {t : T ⟶ W'.toScheme}
    (h : IsWFChain (W.ι.base ⁻¹' Z) (preimageCloseds W.ι D₂) a b) (hT : IsRegular T)
    (hTJ : ∃ J : W'.toScheme.IdealSheafData, (J.support : Set W'.toScheme) ⊆ W'.ι.base ⁻¹' Z ∧
      IsBlowup t J)
    (hTD : IsStrictNormalCrossings
      (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (t ≫ W'.ι) D₂))) :
    IsWFChain Z D₂ (coprod.desc (a ≫ W.ι) (t ≫ W'.ι)) (coprod.desc (b ≫ W.ι) (t ≫ W'.ι)) := by
  obtain ⟨l, V, v, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, hreg, hbl, hst⟩ := h
  obtain ⟨JT, hJTs, hJT⟩ := hTJ
  have hc := isCompl_of_disjoint_of_union_eq_univ W W' hd hu
  refine ⟨l, fun i => V i ⨿ T, fun i => coprod.desc (v i ≫ W.ι) (t ≫ W'.ι),
    ⟨coprod.mapIso e₀ (Iso.refl T), ?_⟩, ⟨coprod.mapIso e₁ (Iso.refl T), ?_⟩,
    fun i => isRegular_coprod (hreg i) hT, fun i => ?_, fun i => ?_⟩
  · ext <;> simp [← he₀]
  · ext <;> simp [← he₁]
  · obtain ⟨J, hJs, hJ⟩ := hbl i
    exact exists_isBlowup_coprod_desc W W' hc (v i) t J JT hJs hJTs hJ hJT
  · rcases hst i with ⟨g, hg, hs, hb⟩ | ⟨g, hg, hs, hb⟩
    · exact Or.inl ⟨coprod.map g (𝟙 T),
        coprod_map_id_isSNCCentreBlowup W W' (v i.succ) (v i.castSucc) t hTD g hg hs hb⟩
    · exact Or.inr ⟨coprod.map g (𝟙 T),
        coprod_map_id_isSNCCentreBlowup W W' (v i.castSucc) (v i.succ) t hTD g hg hs hb⟩

private theorem exists_coprod_preimage_iso_aux_isIso {X₂ : Scheme.{u}} (W W' : X₂.Opens)
    (hd : Disjoint (W : Set X₂) (W' : Set X₂)) (hu : (W : Set X₂) ∪ W' = Set.univ) :
    IsIso (coprod.desc W.ι W'.ι) := by
  have hc : IsCompl W.ι.opensRange W'.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext1
      rw [Opens.coe_inf, Opens.coe_bot]
      exact Set.disjoint_iff_inter_eq_empty.mp hd
    · rw [codisjoint_iff]
      ext1
      rw [Opens.coe_sup, Opens.coe_top]
      exact hu
  obtain ⟨e⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl W.ι W'.ι hc
  have h : coprod.desc W.ι W'.ι =
      ((coprodIsCoprod W.toScheme W'.toScheme).coconePointUniqueUpToIso e).hom := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc]
      exact ((coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom e ⟨WalkingPair.left⟩).symm
    · rw [coprod.inr_desc]
      exact ((coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom e ⟨WalkingPair.right⟩).symm
  rw [h]
  exact Iso.isIso_hom _

theorem exists_coprod_preimage_iso {X₁ X₂ : Scheme.{u}} (φ : X₁ ⟶ X₂) (W W' : X₂.Opens)
    (hd : Disjoint (W : Set X₂) (W' : Set X₂)) (hu : (W : Set X₂) ∪ W' = Set.univ) :
    ∃ e : (φ ⁻¹ᵁ W).toScheme ⨿ (φ ⁻¹ᵁ W').toScheme ≅ X₁,
      e.hom ≫ φ = coprod.desc ((φ ∣_ W) ≫ W.ι) ((φ ∣_ W') ≫ W'.ι) := by
  have hd' : Disjoint ((φ ⁻¹ᵁ W : X₁.Opens) : Set X₁) ((φ ⁻¹ᵁ W' : X₁.Opens) : Set X₁) :=
    hd.preimage _
  have hu' : ((φ ⁻¹ᵁ W : X₁.Opens) : Set X₁) ∪ ((φ ⁻¹ᵁ W' : X₁.Opens) : Set X₁) = Set.univ := by
    show φ.base ⁻¹' (W : Set X₂) ∪ φ.base ⁻¹' (W' : Set X₂) = Set.univ
    rw [← Set.preimage_union, hu, Set.preimage_univ]
  have := exists_coprod_preimage_iso_aux_isIso (φ ⁻¹ᵁ W) (φ ⁻¹ᵁ W') hd' hu'
  refine ⟨asIso (coprod.desc (φ ⁻¹ᵁ W).ι (φ ⁻¹ᵁ W').ι), ?_⟩
  apply coprod.hom_ext <;> simp [morphismRestrict_ι]

theorem isIso_coprod_desc_ι {X₂ : Scheme.{u}} (W W' : X₂.Opens)
    (hd : Disjoint (W : Set X₂) (W' : Set X₂)) (hu : (W : Set X₂) ∪ W' = Set.univ) :
    IsIso (coprod.desc W.ι W'.ι) :=
  exists_coprod_preimage_iso_aux_isIso W W' hd hu

private theorem isWeakFactorisation_of_clopen_split_aux_support {X : Scheme.{u}} (D : Closeds X)
    (I : X.IdealSheafData) (V : X.Opens) :
    ((preimageCloseds V.ι D : Closeds V.toScheme) : Set V.toScheme) ∪
        ((I.comap V.ι).support : Set V.toScheme) =
      V.ι.base ⁻¹' ((D : Set X) ∪ (I.support : Set X)) := by
  rw [Scheme.IdealSheafData.support_comap, Set.preimage_union]
  rfl

private theorem isWeakFactorisation_of_clopen_split_aux_comp {A B C : Scheme.{u}} (f : A ⟶ B)
    (g : B ⟶ C) (D : Closeds C) :
    preimageCloseds (f ≫ g) D = preimageCloseds f (preimageCloseds g D) := by
  ext x
  simp [preimageCloseds]

private theorem isWeakFactorisation_of_clopen_split_aux_id (X : Scheme.{u}) :
    IsBlowup (𝟙 X) ⊤ := by
  refine ⟨?_, fun T g _ => ⟨g, Category.comp_id g, fun h hh => by simpa using hh⟩⟩
  rw [Scheme.IdealSheafData.comap_id]
  intro x
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨⟨U, hU⟩, 1, hxU, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  rfl

private theorem isWeakFactorisation_of_clopen_split_aux_braiding {A B X : Scheme.{u}} (p : A ⟶ X)
    (q : B ⟶ X) : (coprod.braiding A B).hom ≫ coprod.desc q p = coprod.desc p q := by
  apply coprod.hom_ext
  · rw [coprod.braiding_hom, coprod.inl_desc_assoc, coprod.inr_desc, coprod.inl_desc]
  · rw [coprod.braiding_hom, coprod.inr_desc_assoc, coprod.inl_desc, coprod.inr_desc]

theorem isWeakFactorisation_of_clopen_split {k : Type u} [Field k] {X₂ X₁ : Scheme.{u}}
    {s₂ : X₂ ⟶ Spec (CommRingCat.of k)} {φ : X₁ ⟶ X₂} {I : X₂.IdealSheafData} {D₂ : Closeds X₂}
    (h : Hyps s₂ φ I D₂) (W : X₂.Opens) (hW : IsClopen (W : Set X₂))
    (h₁ : IsWeakFactorisation (φ ∣_ W) (I.comap W.ι) (preimageCloseds W.ι D₂))
    (h₂ : IsWeakFactorisation (φ ∣_ clopenCompl W hW) (I.comap (clopenCompl W hW).ι)
      (preimageCloseds (clopenCompl W hW).ι D₂)) :
    IsWeakFactorisation φ I D₂ := by
  set W' := clopenCompl W hW with hW'
  have hd : Disjoint (W : Set X₂) (W' : Set X₂) := disjoint_compl_right
  have hu : (W : Set X₂) ∪ W' = Set.univ := Set.union_compl_self _
  have c₁ := (isWeakFactorisation_iff_isWFChain _ _ _).1 h₁
  rw [isWeakFactorisation_of_clopen_split_aux_support] at c₁
  have c₂ := (isWeakFactorisation_iff_isWFChain _ _ _).1 h₂
  rw [isWeakFactorisation_of_clopen_split_aux_support] at c₂
  
  have g₁ := IsWFChain.glue W W' hd hu c₁ (t := φ ∣_ W') (isRegular_restrict h.reg₁ _)
    ⟨I.comap W'.ι, by
      rw [← isWeakFactorisation_of_clopen_split_aux_support D₂ I W']
      exact Set.subset_union_right, isBlowup_restrict h.blowup W'⟩
    (by
      rw [isWeakFactorisation_of_clopen_split_aux_comp]
      exact isStrictNormalCrossings_restrict_source h.snc₁ W')
  
  have g₂ := IsWFChain.glue W' W hd.symm ((Set.union_comm _ _).trans hu) c₂ (t := 𝟙 W.toScheme)
    (isRegular_restrict h.reg₂ W)
    ⟨⊤, by rw [Scheme.IdealSheafData.support_top]; exact Set.empty_subset _,
      isWeakFactorisation_of_clopen_split_aux_id _⟩
    (by
      rw [Category.id_comp]
      exact isStrictNormalCrossings_restrict h.snc₂ W)
  have g₂' := g₂.of_iso (coprod.braiding W.toScheme (φ ⁻¹ᵁ W').toScheme)
    (coprod.braiding W.toScheme W'.toScheme)
  simp only [Category.id_comp] at g₁ g₂'
  rw [isWeakFactorisation_of_clopen_split_aux_braiding,
    isWeakFactorisation_of_clopen_split_aux_braiding] at g₂'
  have c := g₁.trans g₂'
  obtain ⟨e, he⟩ := exists_coprod_preimage_iso φ W W' hd hu
  have := isIso_coprod_desc_ι W W' hd hu
  have c' := c.of_iso e.symm (asIso (coprod.desc W.ι W'.ι)).symm
  rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id] at c'
  exact (isWeakFactorisation_iff_isWFChain φ I D₂).2 c'

theorem isWeakFactorisation_of_integral_pieces {k : Type u} [Field k]
    (Q : ∀ X : Scheme.{u}, Closeds X → Prop)
    (hQ : ∀ (X : Scheme.{u}) (W : X.Opens) (D : Closeds X), Q X D → Q W.toScheme (preimageCloseds W.ι D))
    (hint : ∀ (X₂ X₁ : Scheme.{u}) (s₂ : X₂ ⟶ Spec (CommRingCat.of k)) (φ : X₁ ⟶ X₂)
      (I : X₂.IdealSheafData) (D₂ : Closeds X₂), IsIntegral X₂ → Q X₂ D₂ → Hyps s₂ φ I D₂ →
      IsWeakFactorisation φ I D₂) :
    ∀ (n : ℕ) (X₂ X₁ : Scheme.{u}) (s₂ : X₂ ⟶ Spec (CommRingCat.of k)) (φ : X₁ ⟶ X₂)
      (I : X₂.IdealSheafData) (D₂ : Closeds X₂), ncomp X₂ ≤ n → Q X₂ D₂ → Hyps s₂ φ I D₂ →
      IsWeakFactorisation φ I D₂ := by
  intro n
  induction n with
  | zero =>
    intro X₂ X₁ s₂ φ I D₂ hn _ h
    have := isEmpty_of_ncomp_eq_zero h hn
    exact isWeakFactorisation_of_isEmpty h
  | succ n ih =>
    intro X₂ X₁ s₂ φ I D₂ hn hq h
    rcases isEmpty_or_isIntegral_or_split h n hn with hE | hI | ⟨W, hW, hWn, hW'n⟩
    · have := hE
      exact isWeakFactorisation_of_isEmpty h
    · exact hint X₂ X₁ s₂ φ I D₂ hI hq h
    · exact isWeakFactorisation_of_clopen_split h W hW
        (ih _ _ _ _ _ _ hWn (hQ X₂ W D₂ hq) (h.restrict W hW))
        (ih _ _ _ _ _ _ hW'n (hQ X₂ _ D₂ hq) (h.restrict _ (isClopen_clopenCompl W hW)))

theorem weakFactorisationPerfectWithBoundary_of_library (hw : Desingularization.WeakFactorization.WeakFactorizationWithBoundary.{u}) :
    WeakFactorisationPerfectWithBoundary.{u} := by
  intro k _ _ p _ _ X₂ s₂ X₁ φ I D₂ h2 hr2 h1 hr1 hb hbir hD hD1
  exact isWeakFactorisation_of_integral_pieces (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun X₂ X₁ s₂ φ I D₂ hint _ h => integral_caseBd_of_library hw k p s₂ φ I D₂ hint h)
    _ X₂ X₁ s₂ φ I D₂ le_rfl trivial ⟨h2, hr2, h1, hr1, hb, hbir, hD, hD1⟩

theorem weakFactorisationPerfect_of_library (hw : Desingularization.WeakFactorization.WeakFactorization.{u}) :
    WeakFactorisationPerfect.{u} := by
  intro k _ _ p _ _ X₂ s₂ X₁ φ I h2 hr2 h1 hr1 hb hbir
  have := isLocallyNoetherian_of_isSpaceOver h2
  have := isLocallyNoetherian_of_isSpaceOver h1
  exact isWeakFactorisation_of_integral_pieces (fun X D => (D : Set X) = ∅)
    (fun _ W _ hD => preimageCloseds_eq_empty W.ι hD)
    (fun X₂ X₁ s₂ φ I D₂ hint hq h => by
      obtain rfl := closeds_eq_bot_of_empty hq
      exact integral_case_of_library hw k p s₂ φ I hint h)
    _ X₂ X₁ s₂ φ I ⊥ le_rfl Closeds.coe_bot
    ⟨h2, hr2, h1, hr1, hb, hbir, isStrictNormalCrossings_of_empty hr2 ⊥ Closeds.coe_bot,
      isStrictNormalCrossings_of_empty hr1 _ (preimageCloseds_eq_empty φ Closeds.coe_bot)⟩

end WeakFactorisation.Bridge
