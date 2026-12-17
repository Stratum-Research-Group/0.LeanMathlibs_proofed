import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedRingAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension.WeightedLimitGrading
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion MvPolynomial
universe u

section
variable {J nB : ℕ}

def monomialWeight (w : Fin nB → Fin J → ℤ) (d : Fin nB →₀ ℕ) : Fin J → ℤ := ∑ i, d i • w i

theorem monomialWeight_zero (w : Fin nB → Fin J → ℤ) : monomialWeight w 0 = 0 := by simp [monomialWeight]

theorem monomialWeight_add (w : Fin nB → Fin J → ℤ) (d d' : Fin nB →₀ ℕ) : monomialWeight w (d + d') = monomialWeight w d + monomialWeight w d' := by
  simp [monomialWeight, add_smul, Finset.sum_add_distrib]

theorem monomialWeight_single (w : Fin nB → Fin J → ℤ) (i : Fin nB) (n : ℕ) : monomialWeight w (Finsupp.single i n) = n • w i := by
  classical
  simp only [monomialWeight, Finsupp.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), zero_smul]) (by simp), if_pos rfl]
end

section
variable {J nB : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] {I : Ideal S} (𝒢 : GradedModPowers S I J) (ι₁ : S →+* S₁)
  (bv : Fin nB → S₁) (w : Fin nB → Fin J → ℤ)

def weightedLimitSubgroup (l : Fin J → ℤ) : AddSubgroup S₁ where
  carrier := {z | ∀ M : ℕ, ∃ y : MvPolynomial (Fin nB) S, (∀ d, y.coeff d ∈ 𝒢.𝒜 (l - monomialWeight w d)) ∧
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

theorem eval₂Hom_monomial_mem_weightedLimitSubgroup {l : Fin J → ℤ} {s : S} (hs : s ∈ 𝒢.𝒜 l) (d : Fin nB →₀ ℕ) :
    eval₂Hom ι₁ bv (monomial d s) ∈ weightedLimitSubgroup 𝒢 ι₁ bv w (l + monomialWeight w d) := fun _ =>
  ⟨monomial d s, fun d' => by
    classical
    rw [coeff_monomial]; split_ifs with h
    · rw [h, add_sub_cancel_right]; exact hs
    · exact zero_mem _, by simp⟩

theorem nonempty_gradedRing_map_weightedLimitSubgroup (hc3 : ∀ (M : ℕ) (z : S₁), ∃ y : MvPolynomial (Fin nB) S, z - eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M)
    (hinj : ∀ (M : ℕ) (y : MvPolynomial (Fin nB) S), eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M → y ∈ (I.map C) ^ M) (M : ℕ) :
    Nonempty (GradedRing (fun l => (weightedLimitSubgroup 𝒢 ι₁ bv w l).map (Ideal.Quotient.mk ((I.map ι₁) ^ M)).toAddMonoidHom)) := by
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
    eval₂Hom a fun i => AddMonoidAlgebra.single (w i) (q (bv i))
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
  have hX : ∀ d : Fin nB →₀ ℕ, π (monomial d 1) ∈ HomogeneousChartData.weightPiece ρ (monomialWeight w d) := fun d => by
    induction d using Finsupp.induction_linear with
    | zero => simpa [monomialWeight_zero] using HomogeneousChartData.one_mem_weightPiece ρ
    | add d d' h h' => simpa [monomial_mul, ← map_mul, monomialWeight_add] using HomogeneousChartData.mul_mem_weightPiece ρ h h'
    | single i n =>
      rw [← X_pow_eq_monomial, map_pow, HomogeneousChartData.mem_weightPiece_iff, map_pow, hρ, eval₂Hom_X', AddMonoidAlgebra.single_pow,
        monomialWeight_single]
      simp [π]
  have hmono : ∀ l s d, s ∈ 𝒢.𝒜 l → π (monomial d s) ∈ HomogeneousChartData.weightPiece ρ (l + monomialWeight w d) := fun l s d hs => by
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
      by_cases h : m + monomialWeight w d = l
      · rw [if_pos h, HomogeneousChartData.coeff_of_mem_weightPiece (hmono m s d hs) k, h]; simp only [eq_comm]
      · simp [h])
  have himg : ∀ b l, (ρ b).coeff l ∈ (weightedLimitSubgroup 𝒢 ι₁ bv w l).map q.toAddMonoidHom := ind
    (fun b => ∀ l, (ρ b).coeff l ∈ (weightedLimitSubgroup 𝒢 ι₁ bv w l).map q.toAddMonoidHom) (fun l => by simpa using zero_mem _)
    (fun x y hx hy l => by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx l) (hy l))
    (fun m s d hs l => by
      rw [HomogeneousChartData.coeff_of_mem_weightPiece (hmono m s d hs) l]
      split_ifs with h
      · exact ⟨_, h ▸ eval₂Hom_monomial_mem_weightedLimitSubgroup 𝒢 ι₁ bv w hs d, rfl⟩
      · exact zero_mem _)
  have heq : (fun l => (weightedLimitSubgroup 𝒢 ι₁ bv w l).map q.toAddMonoidHom) = fun l => HomogeneousChartData.weightPiece ρ l := by
    funext l
    refine le_antisymm ?_ fun b hb => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, e⟩ := hz M
      have e' : q.toAddMonoidHom z = π y := Ideal.Quotient.eq.2 e
      rw [e', y.as_sum, map_sum]
      exact sum_mem fun d _ => by simpa using hmono (l - monomialWeight w d) _ d (hy d)
    · have := himg b l
      rwa [HomogeneousChartData.coeff_of_mem_weightPiece hb l, if_pos rfl] at this
  rw [heq]
  exact ⟨HomogeneousChartData.gradedRingOfCoaction hε hco⟩

theorem exists_gradedModPowers_weightedLimitSubgroup (hc3 : ∀ (M : ℕ) (z : S₁), ∃ y : MvPolynomial (Fin nB) S, z - eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M)
    (hinj : ∀ (M : ℕ) (y : MvPolynomial (Fin nB) S), eval₂Hom ι₁ bv y ∈ (I.map ι₁) ^ M → y ∈ (I.map C) ^ M) :
    ∃ 𝒢₁ : GradedModPowers S₁ (I.map ι₁) J, 𝒢₁.𝒜 = weightedLimitSubgroup 𝒢 ι₁ bv w ∧ (∀ l s, s ∈ 𝒢.𝒜 l → ι₁ s ∈ 𝒢₁.𝒜 l) ∧
      ∀ i, bv i ∈ 𝒢₁.𝒜 (w i) := by
  have hgr := nonempty_gradedRing_map_weightedLimitSubgroup 𝒢 ι₁ bv w hc3 hinj
  refine ⟨⟨weightedLimitSubgroup 𝒢 ι₁ bv w, fun M => (hgr M).some, fun l' z hz M => ?_⟩, rfl, fun l' s hs => ?_, fun i => ?_⟩
  · obtain ⟨z', hz', e⟩ := hz M
    obtain ⟨y, hy, e'⟩ := hz' M
    exact ⟨y, hy, by simpa using add_mem e e'⟩
  · simpa [monomialWeight_zero] using eval₂Hom_monomial_mem_weightedLimitSubgroup 𝒢 ι₁ bv w hs 0
  · have := eval₂Hom_monomial_mem_weightedLimitSubgroup 𝒢 ι₁ bv w (GradingModPowers.one_mem_homogeneous_zero 𝒢) (Finsupp.single i 1)
    rwa [show (monomial (Finsupp.single i 1) (1 : S) : MvPolynomial (Fin nB) S) = X i from rfl, eval₂Hom_X', monomialWeight_single,
      one_smul, zero_add] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension.WeightedLimitGrading
