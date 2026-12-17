import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NonUnitFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem one_mem_spanIn_iff {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) (a : A) :
    (1 : K) ∈ spanIn (localizationAt A Q) {(a : K)} ↔ a ∉ Q := by
  constructor
  · intro h ha
    exact LaurentAdjoin.not_isUnitIn_localizationAt_of_mem hQ ha
      (RadiusTorsor.isUnitIn_of_one_mem_spanIn (Algebra.subset_adjoin (Or.inl a.2)) h)
  · intro h
    exact RadiusTorsor.one_mem_spanIn_of_isUnitIn (LaurentAdjoin.isUnitIn_localizationAt_of_not_mem h)

theorem isUnitIn_mul {R : Subalgebra Λ K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra Λ K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

def IsNonUnitFraction (A : Subalgebra Λ K) (Q : Ideal A) (z : K) : Prop := ∃ a b : A, a ∈ Q ∧ b ∉ Q ∧ z = a / b

theorem isNonUnitFraction_of_not_isUnitIn {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) {z : K} (hz : z ∈ localizationAt A Q)
    (hu : ¬ IsUnitIn (localizationAt A Q) z) : IsNonUnitFraction A Q z := by
  obtain ⟨a, b, hb, rfl⟩ := (LaurentAdjoin.mem_localizationAt_iff hQ).1 hz
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  rw [div_eq_mul_inv] at hu
  exact hu (isUnitIn_mul (LaurentAdjoin.isUnitIn_localizationAt_of_not_mem ha) (isUnitIn_inv (LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb)))

theorem isNonUnitFraction_zero {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) : IsNonUnitFraction A Q 0 :=
  ⟨0, 1, Q.zero_mem, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, by simp⟩

theorem isNonUnitFraction_add {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) {z z' : K} (h : IsNonUnitFraction A Q z)
    (h' : IsNonUnitFraction A Q z') : IsNonUnitFraction A Q (z + z') := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  refine ⟨a * b' + a' * b, b * b', Q.add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_right _ ha'),
    fun h => (hQ.mem_or_mem h).elim hb hb', ?_⟩
  have h1 := LaurentAdjoin.coe_ne_zero_of_not_mem hb
  have h2 := LaurentAdjoin.coe_ne_zero_of_not_mem hb'
  rw [div_add_div _ _ h1 h2]
  push_cast
  ring

theorem isNonUnitFraction_mul {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) {r z : K} (hr : r ∈ localizationAt A Q)
    (h : IsNonUnitFraction A Q z) : IsNonUnitFraction A Q (r * z) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨x, y, hy, rfl⟩ := (LaurentAdjoin.mem_localizationAt_iff hQ).1 hr
  refine ⟨x * a, y * b, Q.mul_mem_left _ ha, fun h => (hQ.mem_or_mem h).elim hy hb, ?_⟩
  rw [div_mul_div_comm]
  push_cast
  ring

theorem not_isNonUnitFraction_one {A : Subalgebra Λ K} {Q : Ideal A} (h : IsNonUnitFraction A Q 1) : False := by
  obtain ⟨a, b, ha, hb, h1⟩ := h
  have h0 := LaurentAdjoin.coe_ne_zero_of_not_mem hb
  have e : (b : K) = a := by
    have := (eq_div_iff h0).1 h1
    rwa [one_mul] at this
  exact hb (by rw [Subtype.ext e]; exact ha)

theorem exists_mem_eq_isUnitIn_mul {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) {g : K} {S : Set K} (hg0 : g ≠ 0)
    (hgS : g ∈ spanIn (localizationAt A Q) S) (hSg : ∀ s ∈ S, s ∈ spanIn (localizationAt A Q) {g}) :
    ∃ s ∈ S, ∃ w, IsUnitIn (localizationAt A Q) w ∧ s = w * g := by
  by_contra hno
  push Not at hno
  have key : ∀ z ∈ Submodule.span (localizationAt A Q) S, ∃ w, IsNonUnitFraction A Q w ∧ z = w * g := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem s hs =>
        obtain ⟨c, hc, hsc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn (hSg s hs)
        exact ⟨c, isNonUnitFraction_of_not_isUnitIn hQ hc (fun hu => hno s hs c hu hsc), hsc⟩
    | zero => exact ⟨0, isNonUnitFraction_zero hQ, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨w', hw', rfl⟩ := hy
        exact ⟨w + w', isNonUnitFraction_add hQ hw hw', by ring⟩
    | smul r x _ hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        exact ⟨r * w, isNonUnitFraction_mul hQ r.2 hw, by rw [Subalgebra.smul_def]; ring⟩
  obtain ⟨w, hw, hgw⟩ := key g hgS
  have h1 : w = 1 := mul_right_cancel₀ hg0 (hgw.symm.trans (one_mul g).symm)
  exact not_isNonUnitFraction_one (h1 ▸ hw)

theorem pullback_eq_of_eq_spanIn {X : PointSpace Λ K} {π : IdealSheaf Λ K} {A : Subalgebra Λ K} (hX : X = spec A) {S₀ : Set K}
    (hS₀ : ∀ R ∈ spec A, π R = spanIn R S₀) {R : Subalgebra Λ K} (hR : R ∈ spec A) :
    pullback X π R = π R := by
  apply Set.Subset.antisymm
  · rw [hS₀ R hR]
    intro x hx
    have hx' : x ∈ Submodule.span R {f | ∃ R₀ ∈ X, Dominates R R₀ ∧ f ∈ π R₀} := hx
    show x ∈ Submodule.span R S₀
    refine (Submodule.span_le.2 ?_) hx'
    rintro f ⟨R₀, hR₀, hd, hf⟩
    rw [hX] at hR₀
    rw [hS₀ R₀ hR₀] at hf
    exact RadiusTorsor.spanIn_mono hd.1 subset_rfl hf
  · intro f hf
    exact Submodule.subset_span ⟨R, by rw [hX]; exact hR, RadiusTorsor.dominates_refl R, hf⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NonUnitFractions

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NonUnitFractions
universe u

theorem gradedChartBoundaryProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : GradedChartBoundaryProperties Λ := by
  intro K _ _ _ n F A g d hA hX hInv hg hpull
  obtain ⟨S₀, -, -, ⟨f₀, hf₀S, hf₀⟩, hS₀⟩ := F.idl A hA (by rw [hX])
  have hpe : ∀ R ∈ spec A, pullback F.X F.π R = F.π R := fun R hR => pullback_eq_of_eq_spanIn hX hS₀ hR
  have hpg : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {((g : A) : K)} := fun R hR =>
    hpull R (by rw [hX]; exact hR)
  have hZ : ∀ Q : Ideal A, Q.IsPrime → ((1 : K) ∉ pullback F.X F.π (localizationAt A Q) ↔ g ∈ Q) := by
    intro Q hQ
    rw [hpg _ ⟨Q, hQ, rfl⟩, one_mem_spanIn_iff hQ, not_not]
  refine ⟨?_, ?_, ?_⟩
  · intro hB e he
    obtain ⟨m, hm⟩ := he
    have hEQ : ∀ Q : Ideal A, Q.IsPrime → g ∈ Q → e ∈ Q ∨ 1 - e ∈ Q := by
      intro Q hQ hgQ
      have h1 : (e ^ 2 - e) ^ m ∈ Q := (Ideal.span_le.2 (Set.singleton_subset_iff.2 hgQ)) hm
      have h2 : e * (e - 1) ∈ Q := by
        have := hQ.mem_of_pow_mem _ h1
        rwa [show e ^ 2 - e = e * (e - 1) by ring] at this
      rcases hQ.mem_or_mem h2 with h | h
      · exact Or.inl h
      · right
        have := Q.neg_mem h
        rwa [neg_sub] at this
    set A' : Set (Subalgebra Λ K) := {R | R ∈ spec A ∧ (1 : K) ∉ spanIn R {((e : A) : K)}} with hA'
    set B' : Set (Subalgebra Λ K) := {R | R ∈ spec A ∧ (1 : K) ∉ spanIn R {((1 - e : A) : K)}} with hB'
    have key := hB A' B'
      (by
        intro R hR h1
        rw [hX] at hR
        obtain ⟨Q, hQ, rfl⟩ := hR
        rcases hEQ Q hQ ((hZ Q hQ).1 h1) with h | h
        · exact Or.inl ⟨⟨Q, hQ, rfl⟩, fun h' => (one_mem_spanIn_iff hQ e).1 h' h⟩
        · exact Or.inr ⟨⟨Q, hQ, rfl⟩, fun h' => (one_mem_spanIn_iff hQ (1 - e)).1 h' h⟩)
      (by
        rw [Set.disjoint_left]
        rintro R ⟨⟨Q, hQ, rfl⟩, h1⟩ ⟨-, h2⟩
        have he' : e ∈ Q := not_not.1 (mt (one_mem_spanIn_iff hQ e).2 h1)
        have he'' : 1 - e ∈ Q := not_not.1 (mt (one_mem_spanIn_iff hQ (1 - e)).2 h2)
        have := Q.add_mem he' he''
        rw [add_sub_cancel] at this
        exact (Ideal.ne_top_iff_one Q).1 hQ.ne_top this)
      (by
        rintro R ⟨-, h1⟩ R' hR' - hle
        refine ⟨by rw [hX] at hR'; exact hR', fun h => h1 (RadiusTorsor.spanIn_mono hle subset_rfl h)⟩)
      (by
        rintro R ⟨-, h1⟩ R' hR' - hle
        refine ⟨by rw [hX] at hR'; exact hR', fun h => h1 (RadiusTorsor.spanIn_mono hle subset_rfl h)⟩)
    have hmemZ : ∀ Q : Ideal A, Q.IsPrime → g ∈ Q →
        localizationAt A Q ∈ {R | R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R} := fun Q hQ hgQ =>
      ⟨by rw [hX]; exact ⟨Q, hQ, rfl⟩, (hZ Q hQ).2 hgQ⟩
    rcases key with hAe | hBe
    · right
      have : (1 - e) ∈ (Ideal.span {g}).radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro Q ⟨hgQ', hQ⟩
        have hgQ : g ∈ Q := hgQ' (Ideal.subset_span rfl)
        rcases hEQ Q hQ hgQ with h | h
        · exfalso
          have hmem : localizationAt A Q ∈ A' ∩ {R | R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R} :=
            ⟨⟨⟨Q, hQ, rfl⟩, fun h' => (one_mem_spanIn_iff hQ e).1 h' h⟩, hmemZ Q hQ hgQ⟩
          rw [hAe] at hmem
          exact hmem
        · exact h
      exact this
    · left
      have : e ∈ (Ideal.span {g}).radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro Q ⟨hgQ', hQ⟩
        have hgQ : g ∈ Q := hgQ' (Ideal.subset_span rfl)
        rcases hEQ Q hQ hgQ with h | h
        · exact h
        · exfalso
          have hmem : localizationAt A Q ∈ B' ∩ {R | R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R} :=
            ⟨⟨⟨Q, hQ, rfl⟩, fun h' => (one_mem_spanIn_iff hQ (1 - e)).1 h' h⟩, hmemZ Q hQ hgQ⟩
          rw [hBe] at hmem
          exact hmem
      exact this
  · rintro ⟨R, hR, h1⟩ hu
    rw [hX] at hR
    obtain ⟨Q, hQ, rfl⟩ := hR
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hZ Q hQ).1 h1) hu)
  · intro Q hQ
    have hRA : localizationAt A Q ∈ spec A := ⟨Q, hQ, rfl⟩
    obtain ⟨A₁, -, -, hRA₁, -, S, -, hS0, hSR⟩ := F.πdeg0 (localizationAt A Q) (by rw [hX]; exact hRA)
    have hπ : F.π (localizationAt A Q) = spanIn (localizationAt A Q) {((g : A) : K)} := by rw [← hpe _ hRA, hpg _ hRA]
    have hg0 : ((g : A) : K) ≠ 0 := by
      intro h0
      have hf : f₀ ∈ F.π (localizationAt A Q) := by rw [hS₀ _ hRA]; exact Submodule.subset_span hf₀S
      rw [hπ] at hf
      obtain ⟨c, -, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn hf
      exact hf₀ (by rw [hc, h0, mul_zero])
    obtain ⟨s₀, hs₀S, w, hw, hsw⟩ := exists_mem_eq_isUnitIn_mul hQ hg0
      (by rw [← hSR _ hRA₁, hπ]; exact RadiusTorsor.mem_spanIn_self _ _)
      (fun s hs => by rw [← hπ, hSR _ hRA₁]; exact Submodule.subset_span hs)
    have hwdeg : w ∈ F.G.pc (-d) := by
      have := F.G.mul 0 (-d) s₀ ((g : A) : K)⁻¹ (hS0 s₀ hs₀S) (F.G.inv d _ hg)
      rwa [zero_add, hsw, mul_inv_cancel_right₀ hg0] at this
    obtain ⟨a, b, hb, hwab⟩ := (LaurentAdjoin.mem_localizationAt_iff hQ).1 hw.1
    have hb0 := LaurentAdjoin.coe_ne_zero_of_not_mem hb
    have hbw : (b : K) * w = a := by rw [hwab]; field_simp
    obtain ⟨s, c, hc, -, hbs⟩ := GradingProperties.exists_sum_piece_of_mem_homogeneousPart (P := Subalgebra.toSubmodule A) F.G (hInv b.2)
    have hbsum : b = ∑ l ∈ s, (⟨c l, (hc l).2⟩ : A) := Subtype.ext (by simp [hbs])
    obtain ⟨l, hl, hlQ⟩ : ∃ l ∈ s, (⟨c l, (hc l).2⟩ : A) ∉ Q := by
      by_contra hno
      push Not at hno
      exact hb (by rw [hbsum]; exact Q.sum_mem hno)
    have hcA : ∀ m ∈ s.image (fun l => l - d), c (m + d) * w ∈ Subalgebra.toSubmodule A := by
      refine GradingProperties.piece_mem_of_sum_mem_of_le_homogeneousPart F.G hInv (s.image (fun l => l - d)) (fun m => c (m + d) * w) ?_ ?_
      · intro m
        have := F.G.mul (m + d) (-d) _ _ (hc (m + d)).1 hwdeg
        rwa [add_neg_cancel_right] at this
      · rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
        simp only [sub_add_cancel]
        rw [← Finset.sum_mul, ← hbs, hbw]
        exact a.2
    have htA : c l * w ∈ A := by
      have := hcA (l - d) (Finset.mem_image_of_mem _ hl)
      rwa [sub_add_cancel] at this
    refine ⟨⟨c l, (hc l).2⟩, ⟨c l * w, htA⟩, l, hlQ, ?_, (hc l).1, ?_⟩
    · intro ht
      exact LaurentAdjoin.not_isUnitIn_localizationAt_of_mem hQ ht (isUnitIn_mul (LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hlQ) hw)
    · have := F.G.mul l (-d) _ _ (hc l).1 hwdeg
      rwa [← sub_eq_add_neg] at this

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
