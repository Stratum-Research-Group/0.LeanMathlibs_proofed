import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartsOverBasicOpens
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartFromZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CompletedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChartOfChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricRegularStrata
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight extendWeight IsBoundaryConnected HasHomogeneousPrincipalNeighbourhoods adjoinInverse)

universe u

section

variable {p : ℕ} [Fact p.Prime]

def ExistsCharPChartMap (p : ℕ) : Prop :=
  ∀ (n : ℕ) (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (R : Type u) [CommRing R] (πR : R)
    (ι : R →+* S ⧸ Ideal.span {C.definingEquation p}), ι πR = Ideal.Quotient.mk _ C.monomial →
    (∀ m : ℕ, (∀ s : S, ∃ x : R, ∃ y : S, Ideal.Quotient.mk _ s - ι x = Ideal.Quotient.mk _ (C.monomial ^ m * y)) ∧
      ∀ x : R, (∃ y : S, ι x = Ideal.Quotient.mk _ (C.monomial ^ m * y)) → ∃ z : R, x = πR ^ m * z) →
    ∀ (Rb : Type u) [CommRing Rb] [IsDomain Rb] [IsNoetherianRing Rb] [CharP Rb p] (πRb : Rb), πRb ≠ 0 →
    ∀ e1 : R →+* Rb ⧸ Ideal.span {πRb}, Function.Surjective e1 → RingHom.ker e1 = Ideal.span {πR} →
    ∀ xb : Fin n → Rb, πRb = ∏ l, xb l ^ C.α l →
    (∀ l, ∃ a : R, e1 a = Ideal.Quotient.mk _ (xb l) ∧
      ∃ y : S, Ideal.Quotient.mk _ (C.coord l) - ι a = Ideal.Quotient.mk _ (C.monomial * y)) →
    ∃ ιb : Rb →+* S ⧸ Ideal.span {(p : S)},
      ιb πRb = Ideal.Quotient.mk _ C.monomial ∧ (∀ l, ιb (xb l) = Ideal.Quotient.mk _ (C.coord l)) ∧
      (∀ m : ℕ, (∀ s : S, ∃ x : Rb, ∃ y : S, Ideal.Quotient.mk _ s - ιb x = Ideal.Quotient.mk _ (C.monomial ^ m * y)) ∧
        ∀ x : Rb, (∃ y : S, ιb x = Ideal.Quotient.mk _ (C.monomial ^ m * y)) → ∃ z : Rb, x = πRb ^ m * z) ∧
      ∀ (x : R) (x' : Rb) (s sb : S), Ideal.Quotient.mk _ s = ι x → Ideal.Quotient.mk _ sb = ιb x' →
        e1 x = Ideal.Quotient.mk _ x' → s - sb ∈ C.completionIdeal

def ExistsGradedChartOnBasicOpen (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₃ : Type u) [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (Kb : Type u) [Field Kb] [Algebra κ Kb]
    [FaithfulSMul κ Kb] (jj r : ℕ) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (Fb : EquivariantBoundaryVariety κ Kb (jj + r)) (AA : Subalgebra Λ K₃)
    (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}),
    IsTiltedAffinePair (p := p) red t F₃ Fb AA AAb α X Xb eκ →
    ∀ zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X, IsHomogeneousZariskiChart F₃ zh →
    (∃ e' : Fin r ↪ Fin zh.n, zh.C.xs = Finset.univ.map e' ∧
        ∀ i, ((zh.xA (e' i) : zh.A) : K₃) = ((X i : AA) : K₃) ∧ zh.C.α (e' i) = α i) →
    ∀ (g : AA) (l : Fin (jj + r) → ℤ), (g : K₃) ∈ F₃.G.pc l → (g : K₃) ≠ 0 →
    (zh.A : Set K₃) ⊆ adjoinInverse AA (g : K₃) →
    ∃ (S : Type u) (_ : CommRing S) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p zh.n S)
      (ι : adjoinInverse AA (g : K₃) →+* S ⧸ Ideal.span {C.definingEquation p}) (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C (jj + r)),
      C.xs = zh.C.xs ∧ C.α = zh.C.α ∧
      (∀ j (hj : ((zh.xA j : zh.A) : K₃) ∈ adjoinInverse AA (g : K₃)), ι ⟨_, hj⟩ = Ideal.Quotient.mk _ (C.coord j)) ∧
      (∀ j ∈ zh.C.xs, ((zh.xA j : zh.A) : K₃) ∈ F₃.G.pc (𝒢.wt j)) ∧
      IsGradedChartMap 𝒢 F₃.G (adjoinInverse AA (g : K₃)) (C.definingEquation p) ι ∧
      (∃ Φ : zh.S →+* S, (∀ j, Φ (zh.C.coord j) = C.coord j) ∧
        ∀ (a : zh.A) (x : adjoinInverse AA (g : K₃)) (s₀ : zh.S), (x : K₃) = (a : K₃) → zh.fch.ι a = Ideal.Quotient.mk _ s₀ →
          ι x = Ideal.Quotient.mk _ (Φ s₀)) ∧
      ∀ πR : adjoinInverse AA (g : K₃), (πR : K₃) = ∏ i, ((X i : AA) : K₃) ^ α i →
        ∀ m : ℕ, (∀ s : S, ∃ x, ∃ y : S, Ideal.Quotient.mk _ s - ι x = Ideal.Quotient.mk _ (C.monomial ^ m * y)) ∧
          ∀ x, (∃ y : S, ι x = Ideal.Quotient.mk _ (C.monomial ^ m * y)) → ∃ z, x = πR ^ m * z

end

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_adjoinInverse_of_mem {A : Subalgebra k K} {h x : K} (hx : x ∈ A) : x ∈ adjoinInverse A h :=
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse (A : Subalgebra k K) (h : K) : h⁻¹ ∈ adjoinInverse A h := Algebra.subset_adjoin (Or.inr rfl)

theorem fg_adjoinInverse {A : Subalgebra k K} (hA : A.FG) (h : K) : (adjoinInverse A h).FG := by
  classical
  obtain ⟨s, hs⟩ := hA
  refine ⟨insert h⁻¹ s, ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases Finset.mem_insert.1 (by exact_mod_cast hx) with rfl | hx
    · exact inv_mem_adjoinInverse A _
    · exact mem_adjoinInverse_of_mem (hs ▸ Algebra.subset_adjoin hx)
  · rw [adjoinInverse, Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · have : x ∈ Algebra.adjoin k (s : Set K) := by rw [hs]; exact hx
      exact Algebra.adjoin_mono (by intro y hy; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem hy)) this
    · rw [Set.mem_singleton_iff] at hx
      exact Algebra.subset_adjoin (by rw [hx]; exact Finset.mem_coe.2 (Finset.mem_insert_self _ _))

theorem isLocalizationAway_adjoinInverse {A : Subalgebra k K} {g : A} (hg : (g : K) ≠ 0) :
    let _ : Algebra A (adjoinInverse A (g : K)) := (Subalgebra.inclusion (fun _ hx => mem_adjoinInverse_of_mem hx)).toAlgebra
    IsLocalization.Away g (adjoinInverse A (g : K)) := by
  let _ : Algebra A (adjoinInverse A (g : K)) := (Subalgebra.inclusion (fun _ hx => mem_adjoinInverse_of_mem hx)).toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine IsUnit.of_mul_eq_one (⟨((g : K)⁻¹) ^ n, pow_mem (inv_mem_adjoinInverse A _) n⟩ : adjoinInverse A (g : K)) ?_
    apply Subtype.ext
    show (((g ^ n : A)) : K) * ((g : K)⁻¹) ^ n = 1
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ hg, one_pow]
  · intro z
    obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff g.2 hg).1 z.2
    refine ⟨(⟨_, hn⟩, ⟨g ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show (z : K) * ((g ^ n : A) : K) = (g : K) ^ n * z
    push_cast; ring
  · intro x y hxy
    have h2 := congrArg Subtype.val hxy
    have h3 : x = y := Subtype.ext (h2 : (x : K) = y)
    exact ⟨1, by rw [h3]⟩

end

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem prod_pow_eq_prod_pow_of_embedding {M : Type*} [CommMonoid M] {r n : ℕ} (e' : Fin r ↪ Fin n) (xs : Finset (Fin n))
    (hxs : xs = Finset.univ.map e') (α' : Fin n → ℕ) (α : Fin r → ℕ) (hα : ∀ i, α' (e' i) = α i)
    (h0 : ∀ j ∉ xs, α' j = 0) (f : Fin n → M) : ∏ j, f j ^ α' j = ∏ i, f (e' i) ^ α i := by
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun j _ hj => by rw [h0 j hj, pow_zero]), hxs, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by rw [hα]

theorem eq_of_mem_piece_of_mem_piece {n : ℕ} (G : TorusGrading k K n) {x : K} {a b : Fin n → ℤ} (ha : x ∈ G.pc a) (hb : x ∈ G.pc b)
    (hx : x ≠ 0) : a = b := by
  by_contra hab
  exact hx ((Submodule.disjoint_def.1 (G.indep.pairwiseDisjoint hab)) x ha hb)

theorem ne_zero_of_pullback_eq_spanIn {n : ℕ} (F : EquivariantBoundaryVariety k K n) (A : Subalgebra k K) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hX : F.X = spec A) (x : K)
    (hpull : ∀ R ∈ F.X, pullback F.X F.π R = spanIn R {x}) : x ≠ 0 := by
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hSpan⟩ := F.idl A hA (by rw [hX])
  obtain ⟨P, hP⟩ := Ideal.exists_maximal A
  have hRs : localizationAt A P ∈ spec A := ⟨P, hP.isPrime, rfl⟩
  have hR : localizationAt A P ∈ F.X := by rw [hX]; exact hRs
  have hfπ : f ∈ F.π (localizationAt A P) := by rw [hSpan _ hRs]; exact Submodule.subset_span hfS
  have hfp : f ∈ pullback F.X F.π (localizationAt A P) := Submodule.subset_span ⟨_, hR, ⟨le_rfl, subset_rfl⟩, hfπ⟩
  rw [hpull _ hR] at hfp
  intro hx0
  rw [hx0] at hfp
  have hfp' : f ∈ Submodule.span (localizationAt A P) {(0 : K)} := hfp
  rw [Submodule.span_singleton_eq_bot.2 rfl] at hfp'
  exact hf0 ((Submodule.mem_bot _).1 hfp')

theorem isHomogeneous_adjoinInverse {n : ℕ} (G : TorusGrading k K n) {A : Subalgebra k K} (hA : G.IsHomogeneous A) {g : K} {l : Fin n → ℤ}
    (hg : g ∈ G.pc l) : G.IsHomogeneous (adjoinInverse A g) :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_away G hA ⟨l, hg⟩

end

section

variable {p : ℕ} [Fact p.Prime]
variable {Λ K₃ κ Kb : Type u} [CommRing Λ] [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] [Field κ] [Field Kb]
  [Algebra κ Kb] [FaithfulSMul κ Kb] {r : ℕ}

theorem exists_surjective_ringHom_adjoinInverse_ker_eq_span (AA : Subalgebra Λ K₃) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}) (g : AA) (hb : AAb)
    (hg0 : (g : K₃) ≠ 0) (hb0 : (hb : Kb) ≠ 0) (hgb : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (πR : adjoinInverse AA (g : K₃)) (hπR : (πR : K₃) = ∏ i, ((X i : AA) : K₃) ^ α i)
    (πRb : adjoinInverse AAb (hb : Kb)) (hπRb : (πRb : Kb) = ∏ i, ((Xb i : AAb) : Kb) ^ α i) :
    ∃ e1 : adjoinInverse AA (g : K₃) →+* adjoinInverse AAb (hb : Kb) ⧸ Ideal.span {πRb}, Function.Surjective e1 ∧
      RingHom.ker e1 = Ideal.span {πR} ∧
      ∀ (a : AA) (b : AAb) (x : adjoinInverse AA (g : K₃)) (xb : adjoinInverse AAb (hb : Kb)),
        eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (x : K₃) = a → (xb : Kb) = b →
        e1 x = Ideal.Quotient.mk _ xb := by
  let _ : Algebra AA (adjoinInverse AA (g : K₃)) :=
    (Subalgebra.inclusion (fun _ hx => mem_adjoinInverse_of_mem hx)).toAlgebra
  let _ : Algebra AAb (adjoinInverse AAb (hb : Kb)) :=
    (Subalgebra.inclusion (fun _ hx => mem_adjoinInverse_of_mem hx)).toAlgebra
  have _ := isLocalizationAway_adjoinInverse (A := AA) hg0
  have _ := isLocalizationAway_adjoinInverse (A := AAb) hb0
  let e : AA →+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i} := eκ.toRingHom.comp (Ideal.Quotient.mk _)
  have hs : Function.Surjective e := eκ.surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker e = Ideal.span {∏ i, X i ^ α i} := by
    ext a
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    show eκ (Ideal.Quotient.mk _ a) = 0 ↔ _
    exact map_eq_zero_iff eκ eκ.injective
  obtain ⟨e', hs', hk', hc⟩ := exists_surjective_map_localization_ker_eq_span (R' := adjoinInverse AA (g : K₃)) (Rb' := adjoinInverse AAb (hb : Kb)) g hb (∏ i, X i ^ α i) (∏ i, Xb i ^ α i) e hs hk hgb
  have hπ : algebraMap AA (adjoinInverse AA (g : K₃)) (∏ i, X i ^ α i) = πR := Subtype.ext (by
    rw [hπR]; show (((∏ i, X i ^ α i : AA)) : K₃) = _; push_cast; rfl)
  have hπb : algebraMap AAb (adjoinInverse AAb (hb : Kb)) (∏ i, Xb i ^ α i) = πRb := Subtype.ext (by
    rw [hπRb]; show (((∏ i, Xb i ^ α i : AAb)) : Kb) = _; push_cast; rfl)
  subst hπ hπb
  refine ⟨e', hs', hk', fun a b x xb hab hx hxb => ?_⟩
  have e2 : x = algebraMap AA (adjoinInverse AA (g : K₃)) a := Subtype.ext hx
  have e3 : xb = algebraMap AAb (adjoinInverse AAb (hb : Kb)) b := Subtype.ext hxb
  rw [e2, e3]
  exact hc a b hab

theorem exists_mem_piece_and_eq_mk_of_mem_piece {n : ℕ} (G : TorusGrading Λ K₃ n) (Gb : TorusGrading κ Kb n) (AA : Subalgebra Λ K₃) (AAb : Subalgebra κ Kb)
    (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}) (g : AA) (hb : AAb)
    {l : Fin n → ℤ} (hg : (g : K₃) ∈ G.pc l) (hhb : (hb : Kb) ∈ Gb.pc l) (hg0 : (g : K₃) ≠ 0) (hb0 : (hb : Kb) ≠ 0)
    (hgb : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (h19 : ∀ (w : Fin n → ℤ) (a : AA), (a : K₃) ∈ G.pc w →
      ∃ b : AAb, (b : Kb) ∈ Gb.pc w ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b)
    (πRb : adjoinInverse AAb (hb : Kb)) (e1 : adjoinInverse AA (g : K₃) →+* adjoinInverse AAb (hb : Kb) ⧸ Ideal.span {πRb})
    (he1 : ∀ (a : AA) (b : AAb) (x : adjoinInverse AA (g : K₃)) (xb : adjoinInverse AAb (hb : Kb)),
        eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (x : K₃) = a → (xb : Kb) = b →
        e1 x = Ideal.Quotient.mk _ xb)
    (w : Fin n → ℤ) (a : adjoinInverse AA (g : K₃)) (ha : (a : K₃) ∈ G.pc w) :
    ∃ b : adjoinInverse AAb (hb : Kb), (b : Kb) ∈ Gb.pc w ∧ e1 a = Ideal.Quotient.mk _ b := by
  have mA : ∀ a : AA, (a : K₃) ∈ adjoinInverse AA (g : K₃) := fun a => mem_adjoinInverse_of_mem a.2
  have mB : ∀ a : AAb, (a : Kb) ∈ adjoinInverse AAb (hb : Kb) := fun a => mem_adjoinInverse_of_mem a.2
  have mg : (g : K₃)⁻¹ ∈ adjoinInverse AA (g : K₃) := inv_mem_adjoinInverse _ _
  have mh : (hb : Kb)⁻¹ ∈ adjoinInverse AAb (hb : Kb) := inv_mem_adjoinInverse _ _
  obtain ⟨N, hN⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff g.2 hg0).1 a.2
  obtain ⟨b', hb'pc, hb'eq⟩ := h19 (N • l + w) ⟨_, hN⟩ (G.mul _ _ _ _ (pow_mem_piece_nsmul G hg N) ha)
  have k1 := he1 _ _ ⟨_, mA ⟨_, hN⟩⟩ ⟨_, mB b'⟩ hb'eq rfl rfl
  have k2 := he1 g hb ⟨_, mA g⟩ ⟨_, mB hb⟩ hgb rfl rfl
  have k3 : e1 ⟨_, mg⟩ = Ideal.Quotient.mk _ (⟨_, mh⟩ : adjoinInverse AAb (hb : Kb)) := by
    have q1 : e1 ⟨_, mA g⟩ * e1 ⟨_, mg⟩ = 1 := by
      rw [← map_mul, show (⟨_, mA g⟩ * ⟨_, mg⟩ : adjoinInverse AA (g : K₃)) = 1 from Subtype.ext (mul_inv_cancel₀ hg0),
        map_one]
    have q2 : e1 ⟨_, mA g⟩ * Ideal.Quotient.mk _ (⟨_, mh⟩ : adjoinInverse AAb (hb : Kb)) = 1 := by
      rw [k2, ← map_mul, show (⟨_, mB hb⟩ * ⟨_, mh⟩ : adjoinInverse AAb (hb : Kb)) = 1 from
        Subtype.ext (mul_inv_cancel₀ hb0), map_one]
    exact (IsUnit.of_mul_eq_one _ q1).mul_left_cancel (q1.trans q2.symm)
  refine ⟨⟨_, mB b'⟩ * ⟨_, mh⟩ ^ N, ?_, ?_⟩
  · have := Gb.mul _ _ _ _ hb'pc (pow_mem_piece_nsmul Gb (Gb.inv _ _ hhb) N)
    rwa [smul_neg, add_comm (N • l), add_neg_cancel_right] at this
  · have ea : a = ⟨_, mA ⟨_, hN⟩⟩ * ⟨_, mg⟩ ^ N := by
      apply Subtype.ext
      show (a : K₃) = (g : K₃) ^ N * a * ((g : K₃)⁻¹) ^ N
      rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hg0, one_pow, one_mul]
    rw [ea, map_mul, map_pow, k1, k3, ← map_pow, ← map_mul]

end

section

theorem algebraMap_mem_span_boundary_of_not_isUnit {Λ K₃ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃]
    {m n : ℕ} {p : ℕ} (t : Fin m → Λ) (F₃ : EquivariantBoundaryVariety Λ K₃ n) (AA : Subalgebra Λ K₃) (hX : F₃.X = spec AA)
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₃ t) (hp : F₃.p = p)
    (hmax : IsLocalRing.maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t)))
    (xα : K₃) (hxα0 : xα ≠ 0) (hpull : ∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {xα})
    (g : K₃) (hg : g ∈ AA) (hg0 : g ≠ 0) (πR : adjoinInverse AA g) (hπR : (πR : K₃) = xα) (c : Λ) (hc : ¬ IsUnit c) :
    algebraMap Λ (adjoinInverse AA g) c ∈ Ideal.span {πR} := by
  have hcm : c ∈ Ideal.span (insert (p : Λ) (Set.range t)) := by
    rw [← hmax]; exact (IsLocalRing.mem_maximalIdeal c).2 hc
  have key : ∀ R' ∈ spec (adjoinInverse AA g), algebraMap Λ K₃ c ∈ Submodule.span R' {xα} := by
    intro R' hR'
    obtain ⟨hR'A, -⟩ := AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hg hg0 hR'
    have hR'X : R' ∈ F₃.X := by rw [hX]; exact hR'A
    have hsub : ∀ f ∈ F₃.π R', f ∈ Submodule.span R' {xα} := fun f hf => by
      have h' : f ∈ pullback F₃.X F₃.π R' := Submodule.subset_span ⟨R', hR'X, ⟨le_rfl, subset_rfl⟩, hf⟩
      rw [hpull R' hR'X] at h'; exact h'
    refine Submodule.span_induction (p := fun c _ => algebraMap Λ K₃ c ∈ Submodule.span R' {xα}) ?_ ?_ ?_ ?_ hcm
    · rintro x (rfl | ⟨i, rfl⟩)
      · have h' := F₃.pπ R' hR'X
        rw [hp] at h'
        simpa using hsub _ h'
      · exact hsub _ (hsc R' hR'X i)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro a x _ hx
      rw [smul_eq_mul, map_mul]
      have h' := Submodule.smul_mem (Submodule.span R' {xα}) (⟨algebraMap Λ K₃ a, R'.algebraMap_mem a⟩ : R') hx
      rw [Subalgebra.smul_def, smul_eq_mul] at h'
      exact h'
  have hq : algebraMap Λ K₃ c / xα ∈ adjoinInverse AA g := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricRegularStrata.mem_of_forall_mem_spec fun R' hR' => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (key R' hR')
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hxα0, mul_one]; exact a.2
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, hq⟩, Subtype.ext ?_⟩
  show algebraMap Λ K₃ c / xα * (πR : K₃) = algebraMap Λ K₃ c
  rw [hπR, div_mul_cancel₀ _ hxα0]

end

section

variable {p : ℕ} [Fact p.Prime]

theorem existsBaseDoubleChartFromZariskiChart_of_existsGradedChartOnBasicOpen (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hTay : ExistsCharPChartMap.{u} p) (hV : ExistsGradedChartOnBasicOpen Λ hB) : ExistsBaseDoubleChartFromZariskiChart Λ hB := by
  intro K₃ _ _ _ Kb _ _ _ jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g hb l hgl hbl hg0 hb0 heq hzh
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := id hIn
  obtain ⟨S, instS, C, ι, 𝒢, hxs, hα, hX, hwt, hgr, ⟨Φ, hΦt, hΦι⟩, hmod⟩ :=
    hV K₃ Kb jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g l hgl hg0 hzh
  obtain ⟨e', hxs', hco'⟩ := hco
  have mA : ∀ a : AA, (a : K₃) ∈ adjoinInverse AA (g : K₃) := fun a => mem_adjoinInverse_of_mem a.2
  have mB : ∀ a : AAb, (a : Kb) ∈ adjoinInverse AAb (hb : Kb) := fun a => mem_adjoinInverse_of_mem a.2
  let πR : adjoinInverse AA (g : K₃) := ⟨_, mA (∏ i, X i ^ α i)⟩
  let πRb : adjoinInverse AAb (hb : Kb) := ⟨_, mB (∏ i, Xb i ^ α i)⟩
  have hπR : (πR : K₃) = ∏ i, ((X i : AA) : K₃) ^ α i := by
    show (((∏ i, X i ^ α i : AA)) : K₃) = _; push_cast; rfl
  have hπRb : (πRb : Kb) = ∏ i, ((Xb i : AAb) : Kb) ^ α i := by
    show (((∏ i, Xb i ^ α i : AAb)) : Kb) = _; push_cast; rfl
  have hxα0 : (∏ i, ((X i : AA) : K₃) ^ α i) ≠ 0 := ne_zero_of_pullback_eq_spanIn F₃ AA h1 h2 _ h8
  have hxbα0 : (∏ i, ((Xb i : AAb) : Kb) ^ α i) ≠ 0 := ne_zero_of_pullback_eq_spanIn Fb AAb h10 h11 _ h15
  obtain ⟨e1, he1s, he1k, he1c⟩ := exists_surjective_ringHom_adjoinInverse_ker_eq_span AA AAb α X Xb eκ g hb hg0 hb0 heq πR hπR πRb hπRb
  have hmodR := hmod πR hπR
  have hXR : ∀ i, (⟨((X i : AA) : K₃), mA (X i)⟩ : adjoinInverse AA (g : K₃)) = ⟨_, hzh (zh.xA (e' i)).2⟩ :=
    fun i => Subtype.ext (hco' i).1.symm
  have hιX : ∀ i, ι ⟨((X i : AA) : K₃), mA (X i)⟩ = Ideal.Quotient.mk _ (C.coord (e' i)) := fun i => by
    rw [hXR i]; exact hX _ _
  have hreidx : ∀ {M : Type u} [CommMonoid M] (f : Fin zh.n → M), ∏ j, f j ^ C.α j = ∏ i, f (e' i) ^ α i :=
    fun f => prod_pow_eq_prod_pow_of_embedding e' C.xs (by rw [hxs]; exact hxs') C.α α (fun i => by rw [hα]; exact (hco' i).2)
      (fun j hj => C.α_zero j hj) f
  have hπι : ι πR = Ideal.Quotient.mk _ C.monomial := by
    have e0 : πR = ∏ i, (⟨((X i : AA) : K₃), mA (X i)⟩ : adjoinInverse AA (g : K₃)) ^ α i :=
      Subtype.ext (by rw [hπR]; push_cast; rfl)
    rw [e0, map_prod]
    simp only [map_pow, hιX]
    rw [show C.monomial = ∏ j, C.coord j ^ C.α j from rfl, map_prod]
    simp only [map_pow]
    rw [hreidx (fun j => Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (C.coord j))]
  have hlift : ∀ j, ∃ a : adjoinInverse AA (g : K₃), ∃ b : adjoinInverse AAb (hb : Kb), (a : K₃) ∈ F₃.G.pc (𝒢.wt j) ∧
      (b : Kb) ∈ Fb.G.pc (𝒢.wt j) ∧ e1 a = Ideal.Quotient.mk _ b ∧
      ∃ y : S, Ideal.Quotient.mk _ (C.coord j) - ι a = Ideal.Quotient.mk _ (C.monomial * y) := by
    intro j
    obtain ⟨a, ha, y, hy⟩ := hgr.2 (𝒢.wt j) (C.coord j) (𝒢.ht j) 1
    obtain ⟨b, hbpc, hbe⟩ :=
      exists_mem_piece_and_eq_mk_of_mem_piece F₃.G Fb.G AA AAb α X Xb eκ g hb hgl hbl hg0 hb0 heq h19 πRb e1 he1c _ a ha
    exact ⟨a, b, ha, hbpc, hbe, y, by rw [hy, pow_one]⟩
  choose aL bL haL hbL heL hyL using hlift
  classical
  let xb : Fin zh.n → adjoinInverse AAb (hb : Kb) := fun j =>
    if h : ∃ i, e' i = j then ⟨_, mB (Xb h.choose)⟩ else bL j
  have hxbe : ∀ i, xb (e' i) = ⟨_, mB (Xb i)⟩ := fun i => by
    have h : ∃ i', e' i' = e' i := ⟨i, rfl⟩
    have hc : h.choose = i := e'.injective h.choose_spec
    show (if h : ∃ i', e' i' = e' i then (⟨_, mB (Xb h.choose)⟩ : adjoinInverse AAb (hb : Kb)) else bL (e' i)) = _
    rw [dif_pos h]; apply Subtype.ext; show ((Xb h.choose : AAb) : Kb) = _; rw [hc]
  have hxbn : ∀ j, (¬ ∃ i, e' i = j) → xb j = bL j := fun j h => dif_neg h
  have hπxb : πRb = ∏ l, xb l ^ C.α l := by
    rw [hreidx xb]; simp only [hxbe]; apply Subtype.ext; rw [hπRb]; push_cast; rfl
  have hcompat : ∀ l, ∃ a : adjoinInverse AA (g : K₃), e1 a = Ideal.Quotient.mk _ (xb l) ∧
      ∃ y : S, Ideal.Quotient.mk _ (C.coord l) - ι a = Ideal.Quotient.mk _ (C.monomial * y) := by
    intro l
    by_cases h : ∃ i, e' i = l
    · obtain ⟨i, rfl⟩ := h
      refine ⟨⟨_, mA (X i)⟩, ?_, 0, ?_⟩
      · rw [hxbe]; exact he1c (X i) (Xb i) _ _ (h17 i) rfl rfl
      · rw [hιX, sub_self, mul_zero, map_zero]
    · exact ⟨aL l, by rw [hxbn l h]; exact heL l, hyL l⟩
  have hRbfg : (adjoinInverse AAb (hb : Kb)).FG := fg_adjoinInverse h10.1 _
  have _iN : IsNoetherianRing (adjoinInverse AAb (hb : Kb)) := by
    have _ : Algebra.FiniteType κ (adjoinInverse AAb (hb : Kb)) := Subalgebra.fg_iff_finiteType _ |>.1 hRbfg
    exact Algebra.FiniteType.isNoetherianRing κ _
  have _iC : CharP (adjoinInverse AAb (hb : Kb)) p :=
    charP_of_injective_algebraMap (algebraMap κ (adjoinInverse AAb (hb : Kb))).injective p
  have hπRb0 : πRb ≠ 0 := fun h => hxbα0 (by rw [← hπRb, h]; rfl)
  obtain ⟨ιb, hπb, hxbι, hmodb, hsame⟩ :=
    hTay zh.n S C (adjoinInverse AA (g : K₃)) πR ι hπι hmodR (adjoinInverse AAb (hb : Kb)) πRb hπRb0 e1 he1s he1k xb hπxb
      hcompat
  let D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb :=
    { n := zh.n, S := S, instCommRingChartRing := instS, C := C, R := adjoinInverse AA (g : K₃), Rb := adjoinInverse AAb (hb : Kb),
      πR := πR, πRb := πRb, XR := fun j => ⟨_, hzh (zh.xA j).2⟩, XRb := xb, ι := ι, ιb := ιb,
      hX := fun j _ => hX j _, hXb := fun j _ => hxbι j, hπ := hπι, hπb := hπb,
      modπ := hmodR, modπb := hmodb, e1 := e1, e1_surj := he1s, e1_ker := he1k, same1 := hsame,
      algebraMap_mem_span_uniformizer_of_not_isUnit := fun c hc => algebraMap_mem_span_boundary_of_not_isUnit t F₃ AA h2 h4 h3 hB.maxl _ hxα0 h8 (g : K₃) g.2 hg0 πR hπR c hc }
  have hXne : ∀ i, ((X i : AA) : K₃) ≠ 0 := fun i h => hxα0 (Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [h, zero_pow (by have := h7 i; omega)]))
  have hmemxs : ∀ i, e' i ∈ zh.C.xs := fun i => by rw [hxs']; exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have hwe : ∀ i, 𝒢.wt (e' i) = torusWeight jj r i := fun i =>
    eq_of_mem_piece_of_mem_piece F₃.G (by rw [← (hco' i).1]; exact hwt _ (hmemxs i)) (h9 i) (hXne i)
  have hFZ : D.IsFromZariskiChart zh := by
    refine ⟨Equiv.refl _, Φ, fun l => by show l ∈ C.xs ↔ l ∈ zh.C.xs; rw [hxs], fun l => by
      show C.α l = zh.C.α l; rw [hα], fun l => hΦt l, fun l _ => rfl, fun a x s₀ hxa hs₀ => hΦι a x s₀ hxa hs₀, ?_⟩
    intro R'' hR''
    obtain ⟨hR''A, hR''u⟩ := AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away g.2 hg0 hR''
    exact mem_spec_of_le_of_spec_subset (by rw [← h2]; exact zh.sub) hR''A
      (fun x hx => AwayLocalization.away_le (NormalAffineChart.le_of_mem_spec hR''A) hR''u.2.2 (hzh hx))
  refine ⟨D, ⟨⟨⟨g, hb, hg0, hb0, rfl, rfl, heq⟩, ⟨e', by rw [show D.C.xs = zh.C.xs from hxs]; exact hxs', fun i =>
      ⟨(hco' i).1, by show ((xb (e' i) : adjoinInverse AAb (hb : Kb)) : Kb) = _; rw [hxbe],
        by show C.α (e' i) = α i; rw [hα]; exact (hco' i).2⟩⟩, hπR, hπRb, he1c, ⟨xb, hxbι⟩⟩,
    rfl, rfl, isHomogeneous_adjoinInverse F₃.G h5 hgl, isHomogeneous_adjoinInverse Fb.G h13 hbl, 𝒢, hgr, xb, hxbι, fun j => ?_⟩, hFZ⟩
  by_cases h : ∃ i, e' i = j
  · obtain ⟨i, rfl⟩ := h
    show ((xb (e' i) : adjoinInverse AAb (hb : Kb)) : Kb) ∈ _
    rw [hxbe, hwe]; exact h16 i
  · show ((xb j : adjoinInverse AAb (hb : Kb)) : Kb) ∈ _
    rw [hxbn j h]; exact hbL j

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
