import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.WeightZeroCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RestrictedPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement MvPolynomial

universe u

namespace PolynomialLimitPiece

theorem isPBasis_adicCompletion {p : ℕ} (hp : p.Prime) {L : Type u} [CommRing L] [IsNoetherianRing L] {d : ℕ} {t : Fin d → L}
    (hB : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : L)}) (t i))) (cc : Ideal L)
    (hN : IsNoetherianRing (AdicCompletion cc L)) :
    NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion cc L)})
      (algebraMap L (AdicCompletion cc L) (t i))) := by
  set S' := AdicCompletion cc L
  set ι := algebraMap L S'
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hcS' : IsAdicComplete (cc.map ι) S' := AdicCompletion.isAdicComplete_self cc hfg
  set Kp : Ideal L := Ideal.span {(p : L)}
  set Kp' : Ideal S' := Ideal.span {(p : S')}
  have hKle : Kp ≤ Kp'.comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show ι (p : L) ∈ Kp'
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _
  set f : L ⧸ Kp →+* S' ⧸ Kp' := Ideal.quotientMap Kp' ι hKle
  have hBp : ((p : ℕ) : L ⧸ Kp) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Kp), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hB'p : ((p : ℕ) : S' ⧸ Kp') = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Kp'), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hJmap : (cc.map (Ideal.Quotient.mk Kp)).map f = (cc.map ι).map (Ideal.Quotient.mk Kp') := by
    rw [Ideal.map_map, Ideal.map_map, Ideal.quotientMap_comp_mk]
  have hcB' := isAdicComplete_map_quotient _ hcS' Kp'
  rw [← hJmap] at hcB'
  have hlev := isPBasis_map_of_isAdicComplete hp hBp hB'p hB f (cc.map (Ideal.Quotient.mk Kp)) (hfg.map _) hcB' ?_ ?_
  · simpa only [f, Ideal.quotientMap_mk] using hlev
  · rw [hJmap]
    intro n b'
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective b'
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n s')
    refine ⟨Ideal.Quotient.mk Kp x, ?_⟩
    rw [Ideal.quotientMap_mk, ← map_sub, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (sub_algebraMap_mem_of_eval_eq cc hfg s' x hx.symm)
  · rw [hJmap]
    intro n b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.quotientMap_mk, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hb
    obtain ⟨y, hy, hyx⟩ := hb
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hyx
    obtain ⟨z, hz⟩ := hyx
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n z)
    have hev : AdicCompletion.eval cc L n (ι x) = Submodule.Quotient.mk x := by
      show AdicCompletion.eval cc L n (algebraMap L (AdicCompletion cc L) x) = _
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp
    have hιx : ι x = y - (p : L) • z := by
      rw [Algebra.smul_def, map_natCast]; linear_combination hz
    have h3 : (Submodule.Quotient.mk x : L ⧸ (cc ^ n • ⊤ : Submodule L L)) =
        Submodule.Quotient.mk (-((p : L) * w)) := by
      rw [← hev, hιx, map_sub, map_smul, eval_eq_zero_of_mem_map_pow cc hfg y hy, ← hw, zero_sub,
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg]
      rfl
    rw [Submodule.Quotient.eq, sub_neg_eq_add, smul_eq_mul, Ideal.mul_top] at h3
    rw [← Ideal.map_pow]
    have e : Ideal.Quotient.mk Kp x = Ideal.Quotient.mk Kp (x + (p : L) * w) := by
      rw [Ideal.Quotient.eq, sub_add_cancel_left]
      exact Kp.neg_mem (Kp.mul_mem_right w (Ideal.mem_span_singleton_self _))
    rw [e]
    exact Ideal.mem_map_of_mem _ h3

theorem isPBasis_mvPolynomial_append_X {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] {d N : ℕ} {t : Fin d → S}
    (hB : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) :
    NilpotentLifting.IsPBasis p (fun k => Ideal.Quotient.mk (Ideal.span {(p : MvPolynomial (Fin N) S)})
      (Fin.append (fun i => (C (t i) : MvPolynomial (Fin N) S)) (fun j => X j) k)) := by
  have h0 : ((p : ℕ) : S ⧸ Ideal.span {(p : S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair.isPBasis_mvPolynomial_of_natCast_eq_zero (N := N) h0 hB
  have hI : (Ideal.span {(p : S)}).map (C : S →+* MvPolynomial (Fin N) S) = Ideal.span {(p : MvPolynomial (Fin N) S)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e := (quotientEquivQuotientMvPolynomial (σ := Fin N) (Ideal.span {(p : S)})).toRingEquiv.trans
    (Ideal.quotEquivOfEq hI)
  have h2 := isPBasis_map_localization hp.out.pos h1 e.toRingHom 1 (by simp) (fun a' => ⟨e.symm a', 0, by simp⟩)
    (fun a ha => ⟨0, by simpa using ha⟩)
  convert h2 using 2 with k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [e, quotientEquivQuotientMvPolynomial]
  · simp [e, quotientEquivQuotientMvPolynomial]

section
variable {J nB : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] {I : Ideal S} (𝒢 : GradedModPowers S I J) (ι₁ : S →+* S₁)
  (bv : Fin nB → S₁)

def polyLimitPiece (l : Fin J → ℤ) : AddSubgroup S₁ where
  carrier := {z | ∀ M : ℕ, ∃ y : MvPolynomial (Fin nB) S, (∀ d, y.coeff d ∈ 𝒢.𝒜 l) ∧
    z - eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M}
  zero_mem' := fun _ => ⟨0, fun _ => by simpa using zero_mem _, by simp⟩
  add_mem' := fun {a b} ha hb M => by
    obtain ⟨y, hy, e⟩ := ha M
    obtain ⟨y', hy', e'⟩ := hb M
    refine ⟨y + y', fun d => by rw [MvPolynomial.coeff_add_apply]; exact add_mem (hy d) (hy' d), ?_⟩
    rw [map_add, add_sub_add_comm]; exact add_mem e e'
  neg_mem' := fun {a} ha M => by
    obtain ⟨y, hy, e⟩ := ha M
    refine ⟨-y, fun d => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hy d), ?_⟩
    rw [map_neg, ← neg_sub']; exact neg_mem e

theorem eval₂Hom_monomial_mem_polyLimitPiece {l : Fin J → ℤ} {s : S} (hs : s ∈ 𝒢.𝒜 l) (d : Fin nB →₀ ℕ) :
    eval₂Hom ι₁ bv (monomial d s) ∈ polyLimitPiece 𝒢 ι₁ bv l := fun _ =>
  ⟨monomial d s, fun d' => by
    classical
    rw [coeff_monomial]; split_ifs; exacts [hs, zero_mem _], by simp⟩

theorem nonempty_gradedRing_polyLimitPiece_quotient_pow (hc3 : ∀ (M : ℕ) (z : S₁), ∃ y : MvPolynomial (Fin nB) S, z - eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M)
    (hinj : ∀ (M : ℕ) (y : MvPolynomial (Fin nB) S), eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M → y ∈ (I.map C) ^ M) (M : ℕ) :
    Nonempty (GradedRing (fun l => (polyLimitPiece 𝒢 ι₁ bv l).map (Ideal.Quotient.mk ((I.map ι₁) ^ M)).toAddMonoidHom)) := by
  classical
  letI := 𝒢.graded M
  set q := Ideal.Quotient.mk ((I.map ι₁) ^ M) with hq
  let T := S₁ ⧸ (I.map ι₁) ^ M
  let jM : S ⧸ I ^ M →+* T := Ideal.quotientMap _ ι₁ (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)
  let π : MvPolynomial (Fin nB) S →+* T := q.comp (eval₂Hom ι₁ bv)
  have hπ : Function.Surjective π := fun b => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨y, hy⟩ := hc3 M z
    exact ⟨y, (Ideal.Quotient.eq.2 hy).symm⟩
  let a : S →+* AddMonoidAlgebra T (Fin J → ℤ) :=
    (AddMonoidAlgebra.mapRingHom (Fin J → ℤ) jM).comp ((HomogeneousChartData.coaction (GradingModPowers.pieceModPow 𝒢 M)).comp (Ideal.Quotient.mk _))
  let F : MvPolynomial (Fin nB) S →+* AddMonoidAlgebra T (Fin J → ℤ) :=
    eval₂Hom a fun i => AddMonoidAlgebra.single 0 (q (bv i))
  have hker : RingHom.ker π ≤ RingHom.ker F := by
    intro y hy
    have h1 := hinj M y (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    rw [← Ideal.map_pow] at h1
    refine (Ideal.map_le_iff_le_comap.2 fun s hs => ?_ : (I ^ M).map C ≤ RingHom.ker F) h1
    rw [Ideal.mem_comap, RingHom.mem_ker, eval₂Hom_C]
    simp only [a, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hs, map_zero]
  let ρ : T →+* AddMonoidAlgebra T (Fin J → ℤ) := π.liftOfSurjective hπ ⟨F, hker⟩
  have hρ : ∀ y, ρ (π y) = F y := fun y => RingHom.liftOfRightInverse_comp_apply _ _ _ _ y
  have hC : ∀ l s, s ∈ 𝒢.𝒜 l → π (C s) ∈ HomogeneousChartData.weightPiece ρ l := fun l s hs => by
    rw [HomogeneousChartData.mem_weightPiece_iff, hρ, eval₂Hom_C]
    simp only [a, RingHom.comp_apply]
    rw [HomogeneousChartData.coaction_of_mem _ (GradingModPowers.mk_mem_pieceModPow 𝒢 M hs), AddMonoidAlgebra.mapRingHom_single]
    simp [π, jM]
    rfl
  have hX : ∀ d : Fin nB →₀ ℕ, π (monomial d 1) ∈ HomogeneousChartData.weightPiece ρ 0 := fun d => by
    induction d using Finsupp.induction_linear with
    | zero => simpa using HomogeneousChartData.one_mem_weightPiece ρ
    | add d d' h h' => simpa [monomial_mul, ← map_mul] using HomogeneousChartData.mul_mem_weightPiece ρ h h'
    | single i n =>
      rw [← X_pow_eq_monomial, map_pow, HomogeneousChartData.mem_weightPiece_iff, map_pow, hρ, eval₂Hom_X', AddMonoidAlgebra.single_pow]
      simp [π]
  have hmono : ∀ l s d, s ∈ 𝒢.𝒜 l → π (monomial d s) ∈ HomogeneousChartData.weightPiece ρ l := fun l s d hs => by
    simpa [C_mul_monomial, ← map_mul] using HomogeneousChartData.mul_mem_weightPiece ρ (hC l s hs) (hX d)
  have ind : ∀ P : T → Prop, P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ l s d, s ∈ 𝒢.𝒜 l → P (π (monomial d s))) → ∀ b, P b := by
    intro P h0 hadd hm b
    obtain ⟨y, rfl⟩ := hπ b
    induction y using MvPolynomial.induction_on' with
    | add y y' h h' => rw [map_add]; exact hadd _ _ h h'
    | monomial d s =>
      have e : ∀ s : S, π (monomial d s) = jM (Ideal.Quotient.mk _ s) * π (monomial d 1) := fun s => by
        rw [← mul_one s, ← C_mul_monomial, map_mul, mul_one]
        congr 1
        simp [π, jM]
        rfl
      rw [e]
      generalize Ideal.Quotient.mk (I ^ M) s = c
      induction c using DirectSum.Decomposition.inductionOn (GradingModPowers.pieceModPow 𝒢 M) with
      | zero => simpa using h0
      | homogeneous m =>
        obtain ⟨_, s', hs', rfl⟩ := m
        have := hm _ s' d hs'
        rwa [e] at this
      | add m m' h h' => rw [map_add, add_mul]; exact hadd _ _ h h'
  have hε : HomogeneousChartData.IsCounital ρ := ind (fun b => HomogeneousChartData.counit (ρ b) = b) (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    (fun l s d hs => by rw [HomogeneousChartData.mem_weightPiece_iff.1 (hmono l s d hs)]; simp)
  have hco : HomogeneousChartData.IsCoassociative ρ := ind
    (fun b => ∀ l k, (ρ ((ρ b).coeff l)).coeff k = if k = l then (ρ b).coeff l else 0) (by simp)
    (fun x y hx hy l k => by
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx l k, hy l k]; split_ifs <;> simp)
    (fun m s d hs l k => by
      rw [HomogeneousChartData.coeff_of_mem_weightPiece (hmono m s d hs) l]
      by_cases h : m = l
      · rw [if_pos h, HomogeneousChartData.coeff_of_mem_weightPiece (hmono m s d hs) k, h]; simp only [eq_comm]
      · simp [h])
  have himg : ∀ b l, (ρ b).coeff l ∈ (polyLimitPiece 𝒢 ι₁ bv l).map q.toAddMonoidHom := ind
    (fun b => ∀ l, (ρ b).coeff l ∈ (polyLimitPiece 𝒢 ι₁ bv l).map q.toAddMonoidHom) (fun l => by simpa using zero_mem _)
    (fun x y hx hy l => by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx l) (hy l))
    (fun m s d hs l => by
      rw [HomogeneousChartData.coeff_of_mem_weightPiece (hmono m s d hs) l]
      split_ifs with h
      · exact ⟨_, h ▸ eval₂Hom_monomial_mem_polyLimitPiece 𝒢 ι₁ bv hs d, rfl⟩
      · exact zero_mem _)
  have heq : (fun l => (polyLimitPiece 𝒢 ι₁ bv l).map q.toAddMonoidHom) = fun l => HomogeneousChartData.weightPiece ρ l := by
    funext l
    refine le_antisymm ?_ fun b hb => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, e⟩ := hz M
      have e' : q.toAddMonoidHom z = π y := Ideal.Quotient.eq.2 e
      rw [e', y.as_sum, map_sum]
      exact sum_mem fun d _ => hmono l _ d (hy d)
    · have := himg b l
      rwa [HomogeneousChartData.coeff_of_mem_weightPiece hb l, if_pos rfl] at this
  rw [heq]
  exact ⟨HomogeneousChartData.gradedRingOfCoaction hε hco⟩

end
end PolynomialLimitPiece

theorem existsGradedAdicCompletionAdjoin (p : ℕ) [hp : Fact p.Prime] : ExistsGradedAdicCompletionAdjoin.{u} p := by
  intro n S _ Ch nB l 𝒢
  have := Ch.noeth
  let L := MvPolynomial (Fin nB) S
  let cc : Ideal L := Ideal.span {(p : L), C Ch.monomial}
  let S₁ := AdicCompletion cc L
  let ι := algebraMap L S₁
  let ι₁ : S →+* S₁ := ι.comp C
  let bv : Fin nB → S₁ := fun i => ι (X i)
  have hN : IsNoetherianRing S₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian L cc
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hev : ∀ y, eval₂Hom ι₁ bv y = ι y := fun y =>
    RingHom.congr_fun (ringHom_ext (f := eval₂Hom ι₁ bv) (g := ι) (fun s => by simp [ι₁]) (fun i => by simp [bv])) y
  have hI : Ideal.span {(p : S₁), ι₁ Ch.monomial} = cc.map ι := by
    rw [Ideal.map_span, Set.image_pair, map_natCast]; rfl
  have hI' : Ch.completionIdeal.map ι₁ = cc.map ι := by
    rw [← hI, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  have hIC : Ch.completionIdeal.map (C : S →+* L) = cc := by
    rw [StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  have hc : IsAdicComplete (cc.map ι) S₁ := AdicCompletion.isAdicComplete_self cc hfg
  have hc3 : ∀ (M : ℕ) (z : S₁), ∃ y : L, z - eval₂Hom ι₁ bv y ∈ (cc.map ι) ^ M := fun M z => by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L M z)
    exact ⟨x, by rw [hev]; exact sub_algebraMap_mem_of_eval_eq cc hfg z x hx.symm⟩
  have hci : ∀ (M : ℕ) (y : L), eval₂Hom ι₁ bv y ∈ (cc.map ι) ^ M → y ∈ cc ^ M := fun M y hy => by
    rw [hev] at hy
    have h0 := eval_eq_zero_of_mem_map_pow cc hfg _ hy
    have h1 : AdicCompletion.eval cc L M (ι y) = Submodule.Quotient.mk y := by
      show AdicCompletion.eval cc L M (algebraMap L (AdicCompletion cc L) y) = _
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp
    rw [h1, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at h0
    exact h0
  have hfp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p (Fin.append (fun i => ι₁ (Ch.coord i)) bv) := by
    refine ⟨?_, ?_, ?_⟩
    · have h2 := isSMulRegular_algebraMap_of_flat (A := S₁) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair.isSMulRegular_natCast_mvPolynomial (N := nB) Ch.fpair.1)
      simpa using h2
    · refine Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence.isAdicComplete_of_le_of_fg _ hc _ (Submodule.fg_span_singleton _) ?_
      rw [← hI]; exact Ideal.span_mono (by simp)
    · have h3 := PolynomialLimitPiece.isPBasis_adicCompletion hp.out (PolynomialLimitPiece.isPBasis_mvPolynomial_append_X (N := nB) Ch.fpair.2.2) cc hN
      convert h3 using 3 with k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]; rfl
      · simp only [Fin.append_right]; rfl
  let 𝒢₀ : GradedModPowers S Ch.completionIdeal l := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  have hgr := PolynomialLimitPiece.nonempty_gradedRing_polyLimitPiece_quotient_pow 𝒢₀ ι₁ bv (by rw [hI']; exact hc3) (by rw [hI', hIC]; exact hci)
  have hex : ∃ 𝒢₁ : GradedModPowers S₁ (Ch.completionIdeal.map ι₁) l, (∀ l' s, s ∈ 𝒢.𝒜 l' → ι₁ s ∈ 𝒢₁.𝒜 l') ∧ ∀ i, bv i ∈ 𝒢₁.𝒜 0 := by
    refine ⟨⟨PolynomialLimitPiece.polyLimitPiece 𝒢₀ ι₁ bv, fun M => (hgr M).some, fun l' z hz M => ?_⟩, fun l' s hs => ?_, fun i => ?_⟩
    · obtain ⟨z', hz', e⟩ := hz M
      obtain ⟨y, hy, e'⟩ := hz' M
      exact ⟨y, hy, by simpa using add_mem e e'⟩
    · simpa using PolynomialLimitPiece.eval₂Hom_monomial_mem_polyLimitPiece 𝒢₀ ι₁ bv hs 0
    · have := PolynomialLimitPiece.eval₂Hom_monomial_mem_polyLimitPiece 𝒢₀ ι₁ bv (GradingModPowers.one_mem_homogeneous_zero 𝒢₀) (Finsupp.single i 1)
      rwa [show (monomial (Finsupp.single i 1) (1 : S) : L) = X i from rfl, eval₂Hom_X'] at this
  rw [hI'] at hex
  refine ⟨S₁, inferInstance, ι₁, bv, hfp, hN, ?_⟩
  rw [hI]
  exact ⟨hc, hc3, hci, hex⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
