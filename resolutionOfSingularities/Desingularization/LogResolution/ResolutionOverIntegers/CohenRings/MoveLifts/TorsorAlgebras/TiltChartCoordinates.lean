import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
import Mathlib.Algebra.DualNumber
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

universe w u

theorem coord_sub_coord_not_mem_span_definingEquation {n : ℕ} {S : Type w} [CommRing S] {p : ℕ} (hp : p.Prime) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {k : Type w} [Field k] (φ0 : S →+* k) (hpk : (p : k) = 0) (hx : φ0 (∏ i, C.coord i ^ C.α i) = 0)
    {l1 l2 : Fin n} (hne : l1 ≠ l2) : C.coord l1 - C.coord l2 ∉ Ideal.span {C.definingEquation p} := by
  intro hmem
  have hx0 := hx
  rw [map_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨l0, -, hl0⟩ := hx
  rw [map_pow] at hl0
  have hα : C.α l0 ≠ 0 := by
    intro h; rw [h, pow_zero] at hl0; exact one_ne_zero hl0
  have ht0 : φ0 (C.coord l0) = 0 := pow_eq_zero_iff hα |>.1 hl0
  obtain ⟨ls, hls, hls0⟩ : ∃ ls, (ls = l1 ∨ ls = l2) ∧ ls ≠ l0 := by
    by_cases h : l1 = l0
    · exact ⟨l2, Or.inr rfl, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨l1, Or.inl rfl, h⟩
  let δ := C.partialDerivation hp ls
  have hδt : ∀ l, δ (C.coord l) = if l = ls then 1 else 0 := fun l => C.partialDerivation_coord hp ls l
  have hδx : φ0 (δ (∏ i, C.coord i ^ C.α i)) = 0 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l0), Derivation.leibniz, Derivation.leibniz_pow, hδt,
      if_neg (Ne.symm hls0)]
    simp [ht0, hα]
  have hFF : φ0 (C.definingEquation p) = 0 := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, map_mul, map_natCast, hpk]
    rw [hx0]; ring
  have hδFF : φ0 (δ (C.definingEquation p)) = 0 := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, Derivation.map_natCast, Derivation.leibniz,
      smul_eq_mul, map_add, map_mul, hx0, hδx]
    simp
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have h0 : φ0 (δ (C.coord l1 - C.coord l2)) = 0 := by
    rw [← hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hFF, hδFF]; ring
  rw [map_sub, hδt, hδt] at h0
  rcases hls with h | h
  · rw [if_pos h.symm, if_neg (fun h' => hne (h'.trans h).symm)] at h0; simp at h0
  · rw [if_neg (fun h' => hne (h'.trans h)), if_pos h.symm] at h0; simp at h0

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_adjoinInverse (A : Subalgebra k K) (h : K) : A ≤ adjoinInverse A h := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse (A : Subalgebra k K) (h : K) : h⁻¹ ∈ adjoinInverse A h := Algebra.subset_adjoin (Or.inr rfl)

theorem exists_pow_mul_mem_of_mem_adjoinInverse {A : Subalgebra k K} {h x : K} (hh : h ∈ A) (hh0 : h ≠ 0) (hx : x ∈ adjoinInverse A h) :
    ∃ n : ℕ, h ^ n * x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hh0]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (x + y) = h ^ m * (h ^ n * x) + h ^ n * (h ^ m * y) := by ring
    rw [this]; exact add_mem (mul_mem (pow_mem hh _) hn) (mul_mem (pow_mem hh _) hm)
  | mul x y _ _ a b =>
    obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (x * y) = (h ^ n * x) * (h ^ m * y) := by ring
    rw [this]; exact mul_mem hn hm

theorem fg_adjoinInverse {A : Subalgebra k K} (hA : A.FG) (h : K) : (adjoinInverse A h).FG := by
  have e : adjoinInverse A h = A ⊔ Algebra.adjoin k {h⁻¹} := by
    rw [adjoinInverse, Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [e]
  refine hA.sup ?_
  simpa using Subalgebra.fg_adjoin_finset (R := k) ({h⁻¹} : Finset K)

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb} {g : TD.AA} {hb : TD.AAb}

theorem tie_of_mem_charts (hD : D ∈ TD.T.ch) : IsDoubleChartOfTilt TD.AA TD.AAb TD.α TD.XA TD.XbA TD.residueEquiv D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := TD.clauses
  exact h D hD

theorem correspondModUniformizer_mul {x₁ x₂ : TD.Kh} {y₁ y₂ : TD.Kb} (h₁ : CorrespondModUniformizer TD g hb x₁ y₁) (h₂ : CorrespondModUniformizer TD g hb x₂ y₂) :
    CorrespondModUniformizer TD g hb (x₁ * x₂) (y₁ * y₂) := by
  obtain ⟨m₁, a₁, b₁, ha₁, hb₁, hab₁⟩ := h₁
  obtain ⟨m₂, a₂, b₂, ha₂, hb₂, hab₂⟩ := h₂
  refine ⟨m₁ + m₂, a₁ * a₂, b₁ * b₂, ?_, ?_, ?_⟩
  · push_cast; rw [← ha₁, ← ha₂]; ring
  · push_cast; rw [← hb₁, ← hb₂]; ring
  · rw [map_mul, map_mul, hab₁, hab₂, map_mul]

theorem exists_correspondModUniformizer (hg : (g : TD.Kh) ≠ 0) (hRg : D.R = adjoinInverse TD.AA (g : TD.Kh)) (hb0 : (hb : TD.Kb) ≠ 0)
    (hRb : D.Rb = adjoinInverse TD.AAb (hb : TD.Kb)) (x : D.R) : ∃ xb : D.Rb, CorrespondModUniformizer TD g hb (x : TD.Kh) (xb : TD.Kb) := by
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_mem_adjoinInverse g.2 hg (show (x : TD.Kh) ∈ adjoinInverse TD.AA (g : TD.Kh) by rw [← hRg]; exact x.2)
  obtain ⟨b, hb'⟩ := Ideal.Quotient.mk_surjective (TD.residueEquiv (Ideal.Quotient.mk _ ⟨_, hm⟩))
  have hinv : (hb : TD.Kb)⁻¹ ^ m ∈ D.Rb := by rw [hRb]; exact pow_mem (inv_mem_adjoinInverse _ _) m
  have hbm : (b : TD.Kb) ∈ D.Rb := by rw [hRb]; exact le_adjoinInverse _ _ b.2
  refine ⟨⟨_, mul_mem hbm hinv⟩, m, ⟨_, hm⟩, b, ?_, ?_, hb'.symm⟩
  · simp only; ring
  · simp only; rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb0), mul_one]

theorem mk_eq_of_correspondModUniformizer (hD : D ∈ TD.T.ch) (hRg : D.R = adjoinInverse TD.AA (g : TD.Kh)) (hRb : D.Rb = adjoinInverse TD.AAb (hb : TD.Kb))
    (hb0 : (hb : TD.Kb) ≠ 0) (hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) {x : D.R} {xb y : D.Rb}
    {s : D.S} (hc : CorrespondModUniformizer TD g hb (x : TD.Kh) (xb : TD.Kb)) (hx : D.ι x = Ideal.Quotient.mk _ s)
    (hy : D.ιb y = Ideal.Quotient.mk _ s) :
    Ideal.Quotient.mk (Ideal.span {D.πRb}) xb = Ideal.Quotient.mk _ y := by
  obtain ⟨-, -, -, -, he1, -⟩ := tie_of_mem_charts hD
  obtain ⟨m, a, b, hxa, hxb, hab⟩ := hc
  let gR : D.R := ⟨g, by rw [hRg]; exact le_adjoinInverse _ _ g.2⟩
  let hR : D.Rb := ⟨hb, by rw [hRb]; exact le_adjoinInverse _ _ hb.2⟩
  have hu : IsUnit hR := isUnit_iff_exists_inv.2
    ⟨⟨(hb : TD.Kb)⁻¹, by rw [hRb]; exact inv_mem_adjoinInverse _ _⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩
  have e1g : D.e1 gR = Ideal.Quotient.mk _ hR := he1 g hb gR hR hκ rfl rfl
  have e1x : D.e1 (x * gR ^ m) = Ideal.Quotient.mk _ (xb * hR ^ m) :=
    he1 a b _ _ hab (by push_cast; exact hxa) (by push_cast; exact hxb)
  rw [map_mul, map_pow, e1g, map_mul, map_pow] at e1x
  have e1x' : D.e1 x = Ideal.Quotient.mk _ xb := ((hu.map (Ideal.Quotient.mk _)).pow m).mul_right_cancel e1x
  obtain ⟨s2, hs2⟩ := Ideal.Quotient.mk_surjective (D.ιb xb)
  have e3 : s - s2 ∈ D.C.completionIdeal := D.same1 x xb s s2 hx.symm hs2 e1x'
  obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 e3
  have e4 : D.ιb (xb - y) = Ideal.Quotient.mk _ (D.C.monomial ^ 1 * (-w)) := by
    rw [map_sub, ← hs2, hy, ← map_sub, Ideal.Quotient.eq]
    have : s2 - s - D.C.monomial ^ 1 * (-w) = -(u * (p : D.S)) := by rw [pow_one]; linear_combination huw
    rw [this]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨z, hz⟩ := (D.modπb 1).2 _ ⟨_, e4⟩
  rw [Ideal.Quotient.eq, hz, pow_one]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem uniformizer_eq_prod_coord_pow (hD : D ∈ TD.T.ch) : (D.πR : TD.Kh) = ∏ i, TD.coord i ^ TD.α i := by
  obtain ⟨-, -, h, -⟩ := tie_of_mem_charts hD
  exact h

theorem isNoetherianRing_tiltAffineRing (hRb : D.Rb = adjoinInverse TD.AAb (hb : TD.Kb)) :
    IsNoetherianRing D.Rb := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hch, -⟩ := TD.clauses
  have hfg : (D.Rb).FG := by rw [hRb]; exact fg_adjoinInverse hch.1 _
  have : Algebra.FiniteType kb D.Rb := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact Algebra.FiniteType.isNoetherianRing kb D.Rb

theorem tiltReduction_injective (hRb : D.Rb = adjoinInverse TD.AAb (hb : TD.Kb))
    (hne : Ideal.span {(p : D.S), ∏ i, D.C.coord i ^ D.C.α i} ≠ ⊤) : Function.Injective D.ιb := by
  have := isNoetherianRing_tiltAffineRing hRb
  have hπ : Ideal.span {D.πRb} ≠ ⊤ := by
    intro htop
    apply hne
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 (htop.map D.ιb)
    rw [D.hπb] at hv
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hv
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hv
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    refine ⟨-c, s, ?_⟩
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial] at hc
    linear_combination -hc
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : ∀ m : ℕ, x ∈ (Ideal.span {D.πRb}) ^ m := fun m => by
    obtain ⟨z, hz⟩ := (D.modπb m).2 x ⟨0, by rw [hx, mul_zero, map_zero]⟩
    rw [hz, Ideal.span_singleton_pow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h0 := Ideal.iInf_pow_eq_bot_of_isDomain (I := Ideal.span {D.πRb}) hπ
  rw [← Ideal.mem_bot, ← h0]; exact Ideal.mem_iInf.2 hmem

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates
