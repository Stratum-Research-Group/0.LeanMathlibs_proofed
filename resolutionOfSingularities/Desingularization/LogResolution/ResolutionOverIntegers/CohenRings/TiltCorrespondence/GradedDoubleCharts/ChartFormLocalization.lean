import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ChartLiftLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnitsModuloDistinguishedIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace DoubleChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.eq_zero_of_forall_mem_span_pow_succ (V : PerfectCompleteValuation p O) {ϖ : O} (hc : V.v ϖ < 1) (x : O) (hx : ∀ M : ℕ, x ∈ Ideal.span {ϖ} ^ (M + 1)) :
    x = 0 := by
  apply V.eq_zero
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hc
  have h0 := hx n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h0
  obtain ⟨y, hy⟩ := h0
  have h1 : V.v x ≤ V.v ϖ ^ (n + 1) := by
    rw [hy, map_mul, map_pow]; exact mul_le_of_le_one_right (by positivity) (V.le_one y)
  have h2 : V.v ϖ ^ (n + 1) ≤ V.v ϖ ^ n := pow_le_pow_of_le_one (by positivity) (V.le_one ϖ) (Nat.le_succ n)
  exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) hn)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isUnit_tilt_of_tiltPoint_centered (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hleb : D.Rb ≤ D'.Rb) (hu : IsUnit (loc h)) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hιb : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      D'.ιb (Subalgebra.inclusion hleb x) = Ideal.Quotient.mk _ (loc s))
    (τP : TiltPoint V kb Kb) (τ : D.S →+* O) (hle2 : D'.Rb ≤ τP.R)
    (hη : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      τP.η ⟨(x : Kb), hle2 (hleb x.2)⟩ = algebraMap O (FractionRing O) (τ s))
    (hηπ : τP.η ⟨((D'.πRb : D'.Rb) : Kb), hle2 D'.πRb.2⟩ = algebraMap O (FractionRing O) (τ D.C.monomial))
    (hval : ∀ x : D'.Rb, ∃ b : O, τP.η ⟨(x : Kb), hle2 x.2⟩ = algebraMap O (FractionRing O) b)
    (hsmall : V.v (τ D.C.monomial) < 1) : IsUnit (τ h) := by
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : D'.Rb →+* FractionRing O, ∀ x, η₂ x = τP.η ⟨(x : Kb), hle2 x.2⟩ :=
    ⟨τP.η.comp (Subalgebra.inclusion hle2).toRingHom, fun x => rfl⟩
  obtain ⟨x₀, y₀, hx₀⟩ := (D.modπb 1).1 h
  set s₀ := h - D.C.monomial ^ 1 * y₀ with hs₀def
  have hs₀ : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s₀ = D.ιb x₀ := by rw [hs₀def, map_sub, ← hx₀]; ring
  set u₀ := loc s₀ with hu₀def
  have hι₀ : D'.ιb (Subalgebra.inclusion hleb x₀) = Ideal.Quotient.mk _ u₀ := hιb x₀ s₀ hs₀
  have hlu₀ : u₀ = loc h + D'.C.monomial * (-loc y₀) := by
    rw [hu₀def, hs₀def, map_sub, map_mul, map_pow, map_monomial D D' loc e he]; ring
  have huu : IsUnit u₀ := by rw [hlu₀]; exact isUnit_add_monomial_mul D'.C hu _
  obtain ⟨v', hv'⟩ := huu.exists_right_inv
  obtain ⟨y', yy, hy'⟩ := (D'.modπb 1).1 v'
  have hιy : D'.ιb y' = Ideal.Quotient.mk _ v' - Ideal.Quotient.mk _ (D'.C.monomial ^ 1 * yy) := by rw [← hy']; ring
  have h1 : Ideal.Quotient.mk (Ideal.span {(p : D'.S)}) u₀ * Ideal.Quotient.mk _ v' = 1 := by
    rw [← map_mul, hv', map_one]
  obtain ⟨z, hz⟩ := (D'.modπb 1).2 (Subalgebra.inclusion hleb x₀ * y' - 1) ⟨-(u₀ * yy), by
    rw [map_sub, map_mul, map_one, hι₀, hιy]
    simp only [map_mul, map_neg, map_pow]
    linear_combination h1⟩
  obtain ⟨by', hby⟩ := hval y'
  obtain ⟨bz, hbz⟩ := hval z
  have hx₀η : τP.η ⟨((Subalgebra.inclusion hleb x₀ : D'.Rb) : Kb), hle2 (Subalgebra.inclusion hleb x₀).2⟩ =
      algebraMap O (FractionRing O) (τ s₀) := hη x₀ s₀ hs₀
  have hE := congrArg η₂ hz
  simp only [map_sub, map_mul, map_one, map_pow] at hE
  rw [hη₂, hη₂, hη₂, hη₂, hx₀η, hby, hbz, hηπ] at hE
  have hE2 : τ s₀ * by' = 1 + τ D.C.monomial ^ 1 * bz := by
    apply IsFractionRing.injective O (FractionRing O)
    simp only [map_add, map_mul, map_one, map_pow]; rw [← hE]; ring
  have hprod : V.v (τ s₀ * by') = 1 := by
    rw [hE2]; exact v_add_eq_one_of_lt_one V (map_one _) (by rw [pow_one, mul_comm]; exact v_mul_lt_one_of_lt_one V _ hsmall)
  have hs₀u : V.v (τ s₀) = 1 := v_eq_one_of_v_mul_eq_one V hprod
  rw [CorrespondenceUnits.isUnit_iff_v_eq_one V]
  have e2 : τ h = τ s₀ + τ D.C.monomial ^ 1 * τ y₀ := by rw [hs₀def, map_sub, map_mul, map_pow]; ring
  rw [e2]
  exact v_add_eq_one_of_lt_one V hs₀u (by rw [pow_one, mul_comm]; exact v_mul_lt_one_of_lt_one V _ hsmall)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.residueMap_eq_tilt_of_localization (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hleb : D.Rb ≤ D'.Rb)
    (hdense : ∀ (M : ℕ) (s : D'.S), ∃ (a : D.S) (k : ℕ), s * loc h ^ k - loc a ∈ D'.C.completionIdeal ^ M)
    (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hιb : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      D'.ιb (Subalgebra.inclusion hleb x) = Ideal.Quotient.mk _ (loc s))
    (τP : TiltPoint V kb Kb) (τ : D.S →+* O) (τ' : D'.S →+* O) (hτ's : ∀ s, τ' (loc s) = τ s)
    (hτ'J : ∀ (N : ℕ) (s' : D'.S), s' ∈ D'.C.completionIdeal ^ N → τ' s' ∈ Ideal.span {τ D.C.monomial} ^ N)
    (hτh : IsUnit (τ h)) (hsmall : V.v (τ D.C.monomial) < 1) (hle2 : D'.Rb ≤ τP.R)
    (hη : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      τP.η ⟨(x : Kb), hle2 (hleb x.2)⟩ = algebraMap O (FractionRing O) (τ s))
    (hηπ : τP.η ⟨((D'.πRb : D'.Rb) : Kb), hle2 D'.πRb.2⟩ = algebraMap O (FractionRing O) (τ D.C.monomial))
    (hval : ∀ x : D'.Rb, ∃ b : O, τP.η ⟨(x : Kb), hle2 x.2⟩ = algebraMap O (FractionRing O) b)
    (x' : D'.Rb) (s' : D'.S) (hs' : Ideal.Quotient.mk _ s' = D'.ιb x') :
    τP.η ⟨(x' : Kb), hle2 x'.2⟩ = algebraMap O (FractionRing O) (τ' s') := by
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : D'.Rb →+* FractionRing O, ∀ x, η₂ x = τP.η ⟨(x : Kb), hle2 x.2⟩ :=
    ⟨τP.η.comp (Subalgebra.inclusion hle2).toRingHom, fun x => rfl⟩
  obtain ⟨bx, hbx⟩ := hval x'
  have hjxJ : τ D.C.monomial ∈ Ideal.span {τ D.C.monomial} := Ideal.subset_span (Set.mem_singleton _)
  have hmem : τ' s' - bx = 0 := by
    apply eq_zero_of_forall_mem_span_pow_succ V hsmall
    intro M
    obtain ⟨a, k, hak⟩ := hdense (M + 1) s'
    obtain ⟨x₁, y₁, hx₁⟩ := (D.modπb (M + 1)).1 a
    obtain ⟨x₀, y₀, hx₀⟩ := (D.modπb (M + 1)).1 h
    set s₀ := h - D.C.monomial ^ (M + 1) * y₀ with hs₀def
    set s₁ := a - D.C.monomial ^ (M + 1) * y₁ with hs₁def
    have hs₀ : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s₀ = D.ιb x₀ := by rw [hs₀def, map_sub, ← hx₀]; ring
    have hs₁ : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s₁ = D.ιb x₁ := by rw [hs₁def, map_sub, ← hx₁]; ring
    have hls₀ : loc s₀ = loc h - D'.C.monomial ^ (M + 1) * loc y₀ := by
      rw [hs₀def, map_sub, map_mul, map_pow, map_monomial D D' loc e he]
    have hls₁ : loc s₁ = loc a - D'.C.monomial ^ (M + 1) * loc y₁ := by
      rw [hs₁def, map_sub, map_mul, map_pow, map_monomial D D' loc e he]
    obtain ⟨y₃, hy₃⟩ := exists_sub_monomial_pow_mul_mem_of_mem_completionIdeal_pow D'.C (Ideal.span {(p : D'.S)}) 0
      (by rw [mul_zero, sub_zero]; exact Ideal.subset_span (Set.mem_singleton _)) (M + 1) _ hak
    obtain ⟨g₂, hg₂⟩ := sub_dvd_pow_sub_pow (loc s₀) (loc h) k
    obtain ⟨z, hz⟩ := (D'.modπb (M + 1)).2 (x' * Subalgebra.inclusion hleb x₀ ^ k - Subalgebra.inclusion hleb x₁)
      ⟨y₃ + s' * (-(loc y₀) * g₂) + loc y₁, by
        rw [map_sub, map_mul, map_pow, ← hs', hιb x₀ s₀ hs₀, hιb x₁ s₁ hs₁, ← map_pow, ← map_mul, ← map_sub,
          Ideal.Quotient.eq]
        have key : s' * loc s₀ ^ k - loc s₁ - D'.C.monomial ^ (M + 1) * (y₃ + s' * (-(loc y₀) * g₂) + loc y₁) =
            (s' * loc h ^ k - loc a) - D'.C.monomial ^ (M + 1) * y₃ := by
          linear_combination s' * hg₂ + s' * g₂ * hls₀ - hls₁
        rw [key]; exact hy₃⟩
    obtain ⟨bz, hbz⟩ := hval z
    have hx₀η : τP.η ⟨((Subalgebra.inclusion hleb x₀ : D'.Rb) : Kb), hle2 (Subalgebra.inclusion hleb x₀).2⟩ =
        algebraMap O (FractionRing O) (τ s₀) := hη x₀ s₀ hs₀
    have hx₁η : τP.η ⟨((Subalgebra.inclusion hleb x₁ : D'.Rb) : Kb), hle2 (Subalgebra.inclusion hleb x₁).2⟩ =
        algebraMap O (FractionRing O) (τ s₁) := hη x₁ s₁ hs₁
    have hE := congrArg η₂ hz
    simp only [map_sub, map_mul, map_pow] at hE
    rw [hη₂, hη₂, hη₂, hη₂, hη₂, hbx, hx₀η, hx₁η, hηπ, hbz] at hE
    have hE0 : bx * τ s₀ ^ k - τ s₁ - τ D.C.monomial ^ (M + 1) * bz = 0 := by
      apply IsFractionRing.injective O (FractionRing O)
      rw [map_zero]; simp only [map_sub, map_mul, map_pow]; rw [hE]; ring
    have hτs₀ : IsUnit (τ s₀) := by
      rw [CorrespondenceUnits.isUnit_iff_v_eq_one V]
      have e2 : τ s₀ = τ h + τ D.C.monomial ^ (M + 1) * (-(τ y₀)) := by rw [hs₀def, map_sub, map_mul, map_pow]; ring
      rw [e2]
      refine v_add_eq_one_of_lt_one V ((CorrespondenceUnits.isUnit_iff_v_eq_one V _).1 hτh) ?_
      rw [show ∀ x y : O, x ^ (M + 1) * y = (x ^ M * y) * x from fun x y => by ring]
      exact v_mul_lt_one_of_lt_one V _ hsmall
    obtain ⟨iv, hiv⟩ := (hτs₀.pow k).exists_right_inv
    have e1 : τ' s' - bx = ((τ' s' * (τ s₀ ^ k - τ h ^ k) + τ' (s' * loc h ^ k - loc a) + (τ a - τ s₁) -
        τ D.C.monomial ^ (M + 1) * bz) - (bx * τ s₀ ^ k - τ s₁ - τ D.C.monomial ^ (M + 1) * bz)) * iv := by
      rw [map_sub τ', map_mul τ', map_pow τ', hτ's, hτ's]
      linear_combination (-(τ' s' - bx)) * hiv
    rw [e1, hE0, sub_zero]
    refine Ideal.mul_mem_right _ _ ?_
    refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ (hτ'J _ _ hak)) ?_)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hjxJ _))
    · obtain ⟨g₃, hg₃⟩ := sub_dvd_pow_sub_pow (τ s₀) (τ h) k
      rw [hg₃]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_)
      have e4 : τ s₀ - τ h = -(τ D.C.monomial ^ (M + 1) * τ y₀) := by rw [hs₀def, map_sub, map_mul, map_pow]; ring
      rw [e4]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hjxJ _))
    · have e5 : τ a - τ s₁ = τ D.C.monomial ^ (M + 1) * τ y₁ := by rw [hs₁def, map_sub, map_mul, map_pow]; ring
      rw [e5]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hjxJ _)
  rw [hbx, sub_eq_zero.1 hmem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.exists_isChartForm_comp_eq_of_localization (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hleb : D.Rb ≤ D'.Rb) (hu : IsUnit (loc h))
    (hdense : ∀ (M : ℕ) (s : D'.S), ∃ (a : D.S) (k : ℕ), s * loc h ^ k - loc a ∈ D'.C.completionIdeal ^ M)
    (hstrict : ∀ (M : ℕ) (a : D.S), loc a ∈ D'.C.completionIdeal ^ M → ∃ k : ℕ, h ^ k * a ∈ D.C.completionIdeal ^ M)
    (hπRb : ((D'.πRb : D'.Rb) : Kb) = ((D.πRb : D.Rb) : Kb)) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hιb : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      D'.ιb (Subalgebra.inclusion hleb x) = Ideal.Quotient.mk _ (loc s))
    (τP : TiltPoint V kb Kb) (τ : D.S →+* O) (ht : D.IsChartForm V τP τ)
    (hc : ∀ x : D'.Rb, ∃ hx : (x : Kb) ∈ τP.R, τP.η ⟨(x : Kb), hx⟩ ∈ Set.range (algebraMap O (FractionRing O))) :
    ∃ τ', D'.IsChartForm V τP τ' ∧ τ'.comp loc = τ := by
  obtain ⟨hR, ⟨hx0, hx1⟩, hη⟩ := ht
  have hτx : τ D.C.monomial = boundaryMonomialAt D.C τ := map_monomial_eq_boundaryMonomialAt D.C τ
  have hsmall : V.v (τ D.C.monomial) < 1 := by rw [hτx]; exact hx1
  have hJ : IsAdicComplete (Ideal.span {τ D.C.monomial}) O := by rw [hτx]; exact V.complete _ hx0 hx1
  have hgI : ∀ x ∈ D.C.completionIdeal, τ x ∈ Ideal.span {τ D.C.monomial} := by
    intro x hx
    have hmap : Ideal.map τ D.C.completionIdeal ≤ Ideal.span {τ D.C.monomial} := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl
      · rw [SetLike.mem_coe, map_natCast, CharP.cast_eq_zero]; exact Ideal.zero_mem _
      · exact Ideal.subset_span (Set.mem_singleton _)
    exact hmap (Ideal.mem_map_of_mem τ hx)
  have hle2 : D'.Rb ≤ τP.R := fun x hx => (hc ⟨x, hx⟩).1
  have hval : ∀ x : D'.Rb, ∃ b : O, τP.η ⟨(x : Kb), hle2 x.2⟩ = algebraMap O (FractionRing O) b := by
    intro x
    obtain ⟨_, b, hb⟩ := hc x
    exact ⟨b, hb.symm⟩
  have hη' : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      τP.η ⟨(x : Kb), hle2 (hleb x.2)⟩ = algebraMap O (FractionRing O) (τ s) := fun x s hs => hη x s hs
  have hηπ : τP.η ⟨((D'.πRb : D'.Rb) : Kb), hle2 D'.πRb.2⟩ = algebraMap O (FractionRing O) (τ D.C.monomial) := by
    have hsub : (⟨((D'.πRb : D'.Rb) : Kb), hle2 D'.πRb.2⟩ : τP.R) = ⟨((D.πRb : D.Rb) : Kb), hR D.πRb⟩ :=
      Subtype.ext hπRb
    rw [hsub]; exact hη D.πRb D.C.monomial D.hπb.symm
  have hτh := isUnit_tilt_of_tiltPoint_centered V D D' loc h hleb hu e he hιb τP τ hle2 hη' hηπ hval hsmall
  obtain ⟨τ', hτ'c, hτ'J⟩ := AdicExtension.exists_ringHom_comp_eq_of_isAdicComplete loc h D.C.completionIdeal D'.C.completionIdeal τ _ hdense hstrict hgI hτh hJ
  have hτ's : ∀ s, τ' (loc s) = τ s := fun s => by rw [← RingHom.comp_apply, hτ'c]
  refine ⟨τ', ⟨fun x => (hc x).1, ?_, fun x' s' hs' => residueMap_eq_tilt_of_localization V D D' loc h hleb hdense e he hιb τP τ τ' hτ's
    hτ'J hτh hsmall hle2 hη' hηπ hval x' s' hs'⟩, hτ'c⟩
  rw [IsTiltPoint, ← boundaryMonomialAt_comp D D' loc e he, hτ'c]; exact ⟨hx0, hx1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.liftTiltCompatibleWithLocalization (V : PerfectCompleteValuation p O) : LiftTiltCompatibleWithLocalization V Λ K kb Kb t := by
  intro D D' loc h hle hleb hu hs hk hst hFF hπR hπRb he hιc hιbc
  obtain ⟨e, he⟩ := he
  exact ⟨isChartLift_comp_of_le V D D' loc hle hFF e he hιc, isChartForm_comp_of_le V D D' loc hleb e he hιbc,
    fun P j hj hc => exists_isChartLift_comp_eq V D D' loc h hle hu hs hst hFF hπR e he hιc P j hj hc,
    fun τP τ ht hc => exists_isChartForm_comp_eq_of_localization V D D' loc h hleb hu hs hst hπRb e he hιbc τP τ ht hc,
    fun j' τ' => corresponds_comp_iff V D D' loc h hu hs hFF e he j' τ'⟩

end DoubleChartLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
