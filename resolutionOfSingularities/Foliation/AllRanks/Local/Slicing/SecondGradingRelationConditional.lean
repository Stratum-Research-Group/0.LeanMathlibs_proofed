import Foliation.AllRanks.Local.Slicing.WeakDataRelationSubfield
import Foliation.AllRanks.Local.Slicing.Statements

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

section

section Reindex

variable {E : Type u} [Field E]

theorem isPartOfRegularParams_comp_equiv {k : Type u} [Field k] [Algebra k E] {S : Subalgebra k E} {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (σ : ι' ≃ ι) {f : ι → E} {hom : E → Prop} (h : IsPartOfRegularParams S f hom) : IsPartOfRegularParams S (f ∘ σ) hom := by
  obtain ⟨hreg, fb, hfb, e, nl, hnl, hspan, hdim⟩ := h
  refine ⟨hreg, fb ∘ σ, fun i => hfb (σ i), e, nl, hnl, ?_, ?_⟩
  · rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]; exact hspan
  · rw [Fintype.card_congr σ]; exact hdim

def sumExponentEquiv (a b : ℕ) : (Fin a ⊕ Fin b → ℤ) ≃ (Fin (a + b) → ℤ) := Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℤ)

theorem sumExponentEquiv_apply {a b : ℕ} (c : Fin a ⊕ Fin b → ℤ) (i : Fin (a + b)) : sumExponentEquiv a b c i = c (finSumFinEquiv.symm i) := rfl

theorem sumExponentEquiv_sub {a b : ℕ} (c c' : Fin a ⊕ Fin b → ℤ) : sumExponentEquiv a b (c - c') = sumExponentEquiv a b c - sumExponentEquiv a b c' := rfl

theorem laurentMonomial_sumExponentEquiv {a b : ℕ} (w : Fin (a + b) → E) (c : Fin a ⊕ Fin b → ℤ) :
    laurentMonomial w (sumExponentEquiv a b c) = laurentMonomial (fun j => w (finSumFinEquiv j)) c := by
  unfold laurentMonomial
  symm
  exact Fintype.prod_equiv finSumFinEquiv _ _ (fun j => by rw [sumExponentEquiv_apply, Equiv.symm_apply_apply])

end Reindex

end

open Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem secondGradingRelation_of_weakDataRelation (h4 : GradedData.KummerRootsRenormalise.{u}) : SecondGradingExists.{u} k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hS hP
  obtain ⟨-, hWD, hAA1, hA1O, hA1fg, hA1ic, ⟨M, hMp, -, hO1eq⟩, -⟩ := hP
  have hA1K : (A1 : Set E) ⊆ D.K := fun z hz => (hA1O hz).2
  have hfrac : ∀ x ∈ D.K, ∃ a ∈ A1, ∃ b ∈ A1, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hS.satisfiesConditionsWithoutDensity.K_eq_fractions x hx
    exact ⟨a, hAA1 ⟨a, ha⟩, b, hAA1 ⟨b, hb⟩, hb0, rfl⟩
  have hWD' := hWD
  rw [hO1eq] at hWD'
  obtain ⟨ups, n', hn', hups, hn'z, hrest⟩ := weakDataMonomialRelationFull_of_renaming k h4 E D.K A1 M hS.satisfiesConditionsWithoutDensity.isAlgClosed
    hS.satisfiesConditionsWithoutDensity.isAlgebraic hA1K hA1fg hA1ic hfrac hMp (C.r + D.numBoundary) C.chartRootOrder (fun i => chartBoundaryFin C i ^ C.chartRootOrder) (chartBoundaryFin C) hWD'
  obtain ⟨hInd, hDec, hRSP, hCap, hCong⟩ := hrest
  set ep : Fin C.r ⊕ Fin D.numBoundary → E := fun b => ups (finSumFinEquiv b) with hep
  have hzs : ∀ b, scaledBoundary C ep b = n' (finSumFinEquiv b) := by
    intro b
    rw [hn']
    simp [scaledBoundary, hep, chartBoundaryFin]
  have hzs' : scaledBoundary C ep = fun b => n' (finSumFinEquiv b) := funext hzs
  have hzsz : ∀ b, scaledBoundary C ep b ≠ 0 := fun b => by rw [hzs]; exact hn'z _
  have hmonE : ∀ c, laurentMonomial (scaledBoundary C ep) c = laurentMonomial n' (sumExponentEquiv C.r D.numBoundary c) := fun c => by rw [laurentMonomial_sumExponentEquiv, hzs']
  have hrange : Set.range (scaledBoundary C ep) = Set.range n' := by
    rw [hzs']
    exact EquivLike.range_comp n' finSumFinEquiv
  have hOsh : scaledBoundaryNormalization C ep = (integralClosure (localizationAt A1 M) E).restrictScalars k ⊓
      ((IntermediateField.adjoin D.K (Set.range n')).restrictScalars k).toSubalgebra := by
    have hInt : ∀ z : E, IsIntegral (chartIntersectBase C) z ↔ IsIntegral (localizationAt A1 M) z := fun z => by
      have key : ∀ S T : Subalgebra k E, S = T → (IsIntegral S z ↔ IsIntegral T z) := by
        rintro S T rfl; exact Iff.rfl
      exact key _ _ hO1eq
    unfold scaledBoundaryNormalization
    ext z
    rw [Algebra.mem_inf, Algebra.mem_inf, Subalgebra.mem_restrictScalars, Subalgebra.mem_restrictScalars,
      mem_integralClosure_iff, mem_integralClosure_iff, hInt]
    unfold scaledBoundaryField
    rw [hrange]
  have hOK : ∀ z ∈ chartIntersectBase C, z ∈ D.K := fun z hz => hz.2
  have hmp : 0 < C.chartRootOrder := hWD.1

  have hpowK : ∀ b, scaledBoundary C ep b ^ C.chartRootOrder ∈ D.K := by
    intro b
    rw [hzs, hn', mul_pow]
    have h1 : ups (finSumFinEquiv b) ^ C.chartRootOrder ∈ chartIntersectBase C := by rw [hO1eq]; exact (hups _).1
    have h2 : chartBoundaryFin C (finSumFinEquiv b) ^ C.chartRootOrder ∈ chartIntersectBase C := hWD.2.1 _
    exact D.K.mul_mem (hOK _ h1) (hOK _ h2)

  let M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ) :=
    { carrier := {c | laurentMonomial (scaledBoundary C ep) c ∈ D.K}
      zero_mem' := by
        show laurentMonomial (scaledBoundary C ep) 0 ∈ D.K
        simp [laurentMonomial]
      add_mem' := by
        intro c d hc hd
        show laurentMonomial (scaledBoundary C ep) (c + d) ∈ D.K
        rw [laurentMonomial_add hzsz]
        exact D.K.mul_mem hc hd
      neg_mem' := by
        intro c hc
        show laurentMonomial (scaledBoundary C ep) (-c) ∈ D.K
        rw [laurentMonomial_neg]
        exact D.K.inv_mem hc }
  have hM1 : ∀ c, c ∈ M1 ↔ laurentMonomial (scaledBoundary C ep) c ∈ D.K := fun c => Iff.rfl
  have hmpM : ∀ c, C.chartRootOrder • c ∈ M1 := by
    intro c
    rw [hM1]
    have e : laurentMonomial (scaledBoundary C ep) (C.chartRootOrder • c) = ∏ b, (scaledBoundary C ep b ^ C.chartRootOrder) ^ c b := by
      unfold laurentMonomial
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast]
    rw [e]
    exact prod_mem fun b _ => zpow_mem (hpowK b) _
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ ∀ c, N • c ∈ M1 := ⟨C.chartRootOrder, hmp, hmpM⟩
  set N1 := Nat.find hex with hN1
  have hN1s : 0 < N1 ∧ ∀ c, N1 • c ∈ M1 := Nat.find_spec hex
  refine ⟨M1, N1, ep, hN1s.1, hN1s.2, ?_, ?_, hM1, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro N' hN' hN'M
    set g := Nat.gcd N1 N' with hg
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hN1s.1
    have hgM : ∀ c, g • c ∈ M1 := by
      intro c
      have e : g • c = (Nat.gcdA N1 N') • (N1 • c) + (Nat.gcdB N1 N') • (N' • c) := by
        ext b
        simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, hg]
        simp only [Pi.mul_apply, Pi.natCast_apply]
        rw [Nat.gcd_eq_gcd_ab]
        ring
      rw [e]
      exact M1.add_mem (M1.zsmul_mem (hN1s.2 c) _) (M1.zsmul_mem (hN'M c) _)
    have hle : N1 ≤ g := Nat.find_min' hex ⟨hgpos, hgM⟩
    have hgN1 : g = N1 := le_antisymm (Nat.le_of_dvd hN1s.1 (Nat.gcd_dvd_left _ _)) hle
    rw [← hgN1]
    exact Nat.gcd_dvd_right _ _
  ·
    intro b
    rw [hO1eq]
    exact hups _
  ·
    intro s hs f hf hsum c hc
    have := hInd (s.map (sumExponentEquiv C.r D.numBoundary).toEmbedding) ?_ (fun a => f ((sumExponentEquiv C.r D.numBoundary).symm a)) ?_ ?_
      (sumExponentEquiv C.r D.numBoundary c) (Finset.mem_map_of_mem _ hc)
    · simpa using this
    · intro a ha a' ha' h
      obtain ⟨c1, hc1, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨c2, hc2, rfl⟩ := Finset.mem_map.1 ha'
      simp only [Equiv.toEmbedding_apply] at h ⊢
      rw [← sumExponentEquiv_sub, ← hmonE] at h
      rw [hs c1 hc1 c2 hc2 ((hM1 _).2 h)]
    · intro a ha
      obtain ⟨c1, hc1, rfl⟩ := Finset.mem_map.1 ha
      simpa using hf c1 hc1
    · rw [Finset.sum_map, ← hsum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      simp [hmonE]
  ·
    intro o ho
    rw [hOsh] at ho
    obtain ⟨s, f, hf, hsum⟩ := hDec o ho
    refine ⟨s.map (sumExponentEquiv C.r D.numBoundary).symm.toEmbedding, fun c => f (sumExponentEquiv C.r D.numBoundary c), ?_, ?_⟩
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc
      simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      rw [hmonE, Equiv.apply_symm_apply, hOsh]
      exact hf a ha
    · rw [hsum, Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hmonE]
  ·
    rw [hOsh, hzs']
    obtain ⟨hreg, fb, hfb, e, nl, hnl, hspan, hdim⟩ :=
      isPartOfRegularParams_comp_equiv (finSumFinEquiv (m := C.r) (n := D.numBoundary)) hRSP
    refine ⟨hreg, fb, hfb, e, nl, fun l => ?_, hspan, hdim⟩
    obtain ⟨c, k₀, hk₀, hc⟩ := hnl l
    refine ⟨(sumExponentEquiv C.r D.numBoundary).symm c, ?_⟩
    show ∃ k₁ ∈ D.K, _ = k₁ * laurentMonomial (scaledBoundary C ep) _
    exact ⟨k₀, hk₀, by rw [hc, hmonE, Equiv.apply_symm_apply]⟩
  ·
    intro z
    rw [hOsh, hO1eq]
    exact hCap z
  ·
    intro z hz
    rw [hOsh] at hz ⊢
    rw [hO1eq]
    exact hCong z hz

end Foliation.AllRanks.Local.Slicing
