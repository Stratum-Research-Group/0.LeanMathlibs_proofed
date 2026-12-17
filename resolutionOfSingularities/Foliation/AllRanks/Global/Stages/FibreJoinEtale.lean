import Foliation.AllRanks.Global.Stages.TwistedChartLemmas

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages

set_option linter.style.haveILetI false

universe u

section Help2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_of_mem_subalgebra {T : Subalgebra k E} {y : E} (hy : y ∈ T) : IsIntegral T y :=
  isIntegral_algebraMap (x := (⟨y, hy⟩ : T))

theorem isIntegral_of_mem_adjoin {T : Subalgebra k E} {S : Set E} (h : ∀ x ∈ S, IsIntegral T x) :
    ∀ x ∈ Algebra.adjoin k S, IsIntegral T x := by
  intro x hx
  have hle : Algebra.adjoin k S ≤ (integralClosure T E).restrictScalars k := Algebra.adjoin_le (fun y hy => h y hy)
  exact hle hx

theorem isIntegral_of_mem_normE {T C : Subalgebra k E} (hC : C ≤ T) : ∀ x ∈ normE C, IsIntegral T x :=
  fun _ hx => isIntegral_mono_subalgebra hC hx.1

theorem adjoin_adjoin_le {S : Set E} {L : IntermediateField k E} (h : S ⊆ L) :
    IntermediateField.adjoin k ((Algebra.adjoin k S : Subalgebra k E) : Set E) ≤ L :=
  IntermediateField.adjoin_le_iff.2 (fun _ hx => (Algebra.adjoin_le (S := L.toSubalgebra) h) hx)

theorem mem_of_mem_normE {C : Subalgebra k E} {L : IntermediateField k E} (h : (C : Set E) ⊆ L) {x : E}
    (hx : x ∈ normE C) : x ∈ L := by
  have h2 : IntermediateField.adjoin k (C : Set E) ≤ L := IntermediateField.adjoin_le_iff.2 h
  exact h2 hx.2

theorem isIntegral_of_mem_normE_adjoin {T C : Subalgebra k E} {S : Set E} (hS : ∀ x ∈ S, IsIntegral T x)
    (hC : C = Algebra.adjoin k S) : ∀ x ∈ normE C, IsIntegral T x := by
  intro x hx
  subst hC
  exact EtaleBaseChange.isIntegral_trans_of_subalgebra (R := T) _ (isIntegral_of_mem_adjoin hS) hx.1

end Help2

section Transport

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isEtaleOverAt_autImage (α : E ≃ₐ[K] E) {A F0 : Subalgebra k E}
    (h : ∀ P0 : Ideal F0, P0.IsPrime → IsEtaleOverAt A F0 (idealSet P0)) (P : Ideal (autImage K α F0)) (hP : P.IsPrime) :
    IsEtaleOverAt (autImage K α A) (autImage K α F0) (idealSet P) := by
  have hP0 : (P.comap (FieldCriterion.autImageHom K α F0)).IsPrime := Ideal.IsPrime.comap _
  have e := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOverAt_autImage α (h _ hP0)
  have hs : α '' idealSet (P.comap (FieldCriterion.autImageHom K α F0)) = idealSet P := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, hy, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, hyw⟩ := Subalgebra.mem_map.1 w.2
      refine ⟨y, ⟨⟨y, hy⟩, ?_, rfl⟩, hyw⟩
      have hw' : FieldCriterion.autImageHom K α F0 ⟨y, hy⟩ = w := Subtype.ext hyw
      show FieldCriterion.autImageHom K α F0 ⟨y, hy⟩ ∈ P
      rw [hw']; exact hw
  rwa [hs] at e

theorem autImage_fibreProductNormalization (α τ : E ≃ₐ[K] E) (B1 B2 : Subalgebra k E) :
    autImage K α (fibreProductNormalization K B1 B2 τ) = normE (Algebra.adjoin k ((autImage K α B1 : Set E) ∪ autImage K (α * τ) B2)) := by
  show autImage K α (normE (Algebra.adjoin k ((B1 : Set E) ∪ autImage K τ B2))) = _
  rw [autImage_normE, autImage_adjoin_union, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]

end Transport

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 2000000 in

theorem fibreProductEtaleOverCharts_of_tensorPrimeLiesOnTwistComponent_of_etaleDescendsAlongEtale (Good : CoverGoodness k E) (hTw : TensorPrimeLiesOnTwistComponent.{u}) (hD : EtaleDescendsAlongEtale.{u}) : EtaleChartTransfer.FibreProductEtaleOverCharts Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov B hB c σ P hP
  haveI : CharZero k := hk0
  haveI := hP
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have hH4 := hcov.2.2.2.2.2.2.2.2.2.2.1
  have hBn : IsNormalDomE B := hB.1
  have hKB := hB.2.1
  have hBcn : IsNormalDomE (CS.chart c) := (hcp c).2.2.2.2.2.2.1
  have hBfib : B ≤ fibreProductNormalization K B (CS.chart c) σ := le_fibreProductNormalization K B (CS.chart c) σ
  have hσfib : autImage K σ (CS.chart c) ≤ fibreProductNormalization K B (CS.chart c) σ := autImage_le_fibreProductNormalization K B (CS.chart c) σ

  have hQ : (P.comap (Subalgebra.inclusion hBfib)).IsPrime := Ideal.IsPrime.comap _
  have hQP : idealSet (P.comap (Subalgebra.inclusion hBfib)) = idealSet P ∩ (B : Set E) := IdealDescent.idealSet_comap_inclusion hBfib P
  obtain ⟨c1, σ1, B'', Q'', hQ''p, hBB'', hσB'', hB''n, hQ''B, e1, e2⟩ := hB.2.2 _ hQ
  obtain ⟨-, g1, hg1, hg1Q, et1⟩ := e1
  obtain ⟨-, g2, hg2, hg2Q, et2⟩ := e2
  have hg10 : g1 ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hg1Q
  have hg20 : g2 ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hg2Q
  have hgQ : g1 * g2 ∉ idealSet Q'' := fun h => (IdealDescent.mem_or_mem_idealSet_of_mul_mem hQ''p hg1 hg2 h).elim hg1Q hg2Q
  have hg0 : g1 * g2 ≠ 0 := mul_ne_zero hg10 hg20
  have hgB'' : g1 * g2 ∈ B'' := B''.mul_mem hg1 hg2
  have etC1 : IsEtaleOver B (awayE B'' (g1 * g2)) := isEtaleOver_awayE_mul hg1 hg2 hg10 hg20 et1
  have etC2 : IsEtaleOver (autImage K σ1 (CS.chart c1)) (awayE B'' (g1 * g2)) := by
    have := isEtaleOver_awayE_mul hg2 hg1 hg20 hg10 et2
    rwa [mul_comm] at this
  have hB''C : B'' ≤ awayE B'' (g1 * g2) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨Qc, hQc, hQcc⟩ := exists_prime_awayE hgB'' hg0 Q'' hQ''p hgQ
  have hQcB'' : idealSet Qc ∩ (B'' : Set E) = idealSet Q'' := by
    have := congrArg idealSet hQcc
    rwa [IdealDescent.idealSet_comap_inclusion] at this
  have hQcB : idealSet P ∩ (B : Set E) = idealSet Qc ∩ (B : Set E) := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      have h2 : x ∈ idealSet (P.comap (Subalgebra.inclusion hBfib)) := by rw [hQP]; exact ⟨hx, hxB⟩
      rw [← hQ''B] at h2
      have h1 : x ∈ idealSet Qc ∩ (B'' : Set E) := by rw [hQcB'']; exact h2.1
      exact ⟨h1.1, hxB⟩
    · rintro ⟨hx, hxB⟩
      have h1 : x ∈ idealSet Q'' := by rw [← hQcB'']; exact ⟨hx, hBB'' hxB⟩
      have h2 : x ∈ idealSet (P.comap (Subalgebra.inclusion hBfib)) := by rw [← hQ''B]; exact ⟨h1, hxB⟩
      rw [hQP] at h2
      exact h2

  obtain ⟨ρ, hρB, PP, hPP, hPPN, -⟩ :=
    hTw hE K hKE B (fibreProductNormalization K B (CS.chart c) σ) (awayE B'' (g1 * g2)) hKB hBfib etC1 P Qc hP hQc hQcB
  haveI := hPP
  have hρB' : autImage K ρ B = B := autImage_eq_self_of_forall_apply_eq K ρ hρB
  have etB' : IsEtaleOver B (autImage K ρ (awayE B'' (g1 * g2))) := by
    have := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage ρ etC1
    rwa [hρB'] at this
  set Bc1' := autImage K ρ (autImage K σ1 (CS.chart c1)) with hBc1'
  have etC2' : IsEtaleOver Bc1' (autImage K ρ (awayE B'' (g1 * g2))) := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage ρ etC2
  have hfibT : (fibreProductNormalization K B (CS.chart c) σ) ≤ (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) := fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  have hC'T : (autImage K ρ (awayE B'' (g1 * g2))) ≤ (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) := fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))
  have hBC' : B ≤ (autImage K ρ (awayE B'' (g1 * g2))) := etB'.1

  have hfibint : ∀ T' : Subalgebra k E, B ≤ T' → autImage K σ (CS.chart c) ≤ T' → ∀ y ∈ (fibreProductNormalization K B (CS.chart c) σ), IsIntegral T' y :=
    fun T' h1 h2 => isIntegral_of_mem_normE (Algebra.adjoin_le (Set.union_subset h1 h2))
  have hTint : ∀ T' : Subalgebra k E, B ≤ T' → autImage K σ (CS.chart c) ≤ T' → (autImage K ρ (awayE B'' (g1 * g2))) ≤ T' → ∀ x ∈ (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))), IsIntegral T' x := by
    intro T' h1 h2 h3
    refine isIntegral_of_mem_normE_adjoin (S := ((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))) ?_ rfl
    rintro y (hy | hy)
    · exact hfibint T' h1 h2 y hy
    · exact isIntegral_of_mem_subalgebra (h3 hy)

  set Lf := IntermediateField.adjoin k ((Algebra.adjoin k ((B : Set E) ∪ autImage K σ (CS.chart c)) : Subalgebra k E) : Set E)
    with hLf

  have etFT : IsEtaleOver (fibreProductNormalization K B (CS.chart c) σ) (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) := by
    refine ⟨hfibT, EtaleBaseChange.isEtaleInclusion_of_integral_compositum B (fibreProductNormalization K B (CS.chart c) σ) (autImage K ρ (awayE B'' (g1 * g2))) (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) Lf hBfib etB'.1 etB'.2 (fun x hx => hx.2)
      (fun x hx hi => mem_normE_of_isIntegral _ hx hi) hfibT hC'T
      (fun T' h1 h2 => hTint T' (hBfib.trans h1) (hσfib.trans h1) h2) ?_⟩
    intro x hx
    refine mem_of_mem_normE ?_ hx
    intro y hy
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k ((Lf : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2))))).toSubalgebra) ?_) hy
    rintro z (hz | hz)
    · exact IntermediateField.subset_adjoin k _ (Or.inl hz.2)
    · exact IntermediateField.subset_adjoin k _ (Or.inr hz)

  set α : E ≃ₐ[K] E := ρ * σ1 with hα
  set τ : E ≃ₐ[K] E := α⁻¹ * σ with hτ
  set G := normE (Algebra.adjoin k ((Bc1' : Set E) ∪ autImage K σ (CS.chart c))) with hG
  have hGeq0 : autImage K α (fibreProductNormalization K (CS.chart c1) (CS.chart c) τ) = G := by
    rw [autImage_fibreProductNormalization, hα, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul, hτ, mul_inv_cancel_left]
  have hGeq : autImage K α (normE (Algebra.adjoin k ((CS.chart c1 : Set E) ∪ autImage K τ (CS.chart c)))) = G := hGeq0
  have hGet : ∀ PG : Ideal G, PG.IsPrime →
      IsEtaleOverAt Bc1' G (idealSet PG) ∧ IsEtaleOverAt (autImage K σ (CS.chart c)) G (idealSet PG) := by
    have h1 := isEtaleOverAt_autImage K α (fun P0 hP0 => ((hH4 c1 c τ).1 P0 hP0).1)
    have h2 := isEtaleOverAt_autImage K α (fun P0 hP0 => ((hH4 c1 c τ).1 P0 hP0).2)
    have e1 : autImage K α (CS.chart c1) = Bc1' := by rw [hα, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]
    have e2 : autImage K α (autImage K τ (CS.chart c)) = autImage K σ (CS.chart c) := by
      rw [← Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul, hτ, mul_inv_cancel_left]
    rw [hGeq, e1] at h1
    rw [hGeq, e2] at h2
    exact fun PG hPG => ⟨h1 PG hPG, h2 PG hPG⟩
  have hBc1'G : Bc1' ≤ G := fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  have hσG : autImage K σ (CS.chart c) ≤ G := fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))
  have hGT : G ≤ (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) := normE_mono (Algebra.adjoin_le (Set.union_subset
    (fun x hx => Algebra.subset_adjoin (Or.inr (etC2'.1 hx)))
    (fun x hx => Algebra.subset_adjoin (Or.inl (hσfib hx)))))
  set LG := IntermediateField.adjoin k ((Algebra.adjoin k ((Bc1' : Set E) ∪ autImage K σ (CS.chart c)) : Subalgebra k E) :
    Set E) with hLG
  have hfibLG : ∀ y ∈ (fibreProductNormalization K B (CS.chart c) σ), y ∈ IntermediateField.adjoin k ((LG : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))) := by
    intro y hy
    refine mem_of_mem_normE ?_ hy
    intro z hz
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k ((LG : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2))))).toSubalgebra) ?_) hz
    rintro w (hw | hw)
    · exact IntermediateField.subset_adjoin k _ (Or.inr (hBC' hw))
    · exact IntermediateField.subset_adjoin k _ (Or.inl (hσG hw).2)
  have etGT : IsEtaleOver G (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) := by
    refine ⟨hGT, EtaleBaseChange.isEtaleInclusion_of_integral_compositum Bc1' G (autImage K ρ (awayE B'' (g1 * g2))) (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) LG hBc1'G etC2'.1 etC2'.2 (fun x hx => hx.2)
      (fun x hx hi => mem_normE_of_isIntegral _ hx hi) hGT hC'T
      (fun T' h1 h2 => hTint T' (hBC'.trans h2) (hσG.trans h1) h2) ?_⟩
    intro x hx
    refine mem_of_mem_normE ?_ hx
    intro y hy
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k ((LG : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2))))).toSubalgebra) ?_) hy
    rintro z (hz | hz)
    · exact hfibLG z hz
    · exact IntermediateField.subset_adjoin k _ (Or.inr hz)

  have hPG : (PP.comap (Subalgebra.inclusion hGT)).IsPrime := Ideal.IsPrime.comap _
  have hPGs : idealSet (PP.comap (Subalgebra.inclusion hGT)) = idealSet PP ∩ (G : Set E) := IdealDescent.idealSet_comap_inclusion hGT PP
  obtain ⟨⟨-, h', hh'G, hh'P, eth'⟩, ⟨-, h, hhG, hhP, eth⟩⟩ := hGet _ hPG
  have hhPP : h ∉ idealSet PP := fun hm => hhP (by rw [hPGs]; exact ⟨hm, hhG⟩)
  have hh'PP : h' ∉ idealSet PP := fun hm => hh'P (by rw [hPGs]; exact ⟨hm, hh'G⟩)
  have hh0 : h ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hhPP

  have etσT : IsEtaleOverAt (autImage K σ (CS.chart c)) (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) (idealSet PP) :=
    ⟨hσfib.trans hfibT, h, hGT hhG, hhPP,
      isEtaleOver_trans eth (InitialCharts.isEtaleOver_awayE_of_isEtaleOver etGT hhG hh0)⟩

  have hCn : IsNormalDomE (awayE B'' (g1 * g2)) := CentreLocus.isNormalDomE_awayE hB''n hgB'' hg0
  have hC'eq : normE (autImage K ρ (awayE B'' (g1 * g2))) = (autImage K ρ (awayE B'' (g1 * g2))) := by rw [← autImage_normE, normE_eq_self hCn]
  have hTT' : (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) ≤ awayE (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) h' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hGh' : awayE G h' ≤ awayE (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) h' := Algebra.adjoin_mono (Set.union_subset_union_left _ hGT)
  have hGG' : G ≤ awayE G h' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : h'⁻¹ ∈ awayE G h' := Algebra.subset_adjoin (Or.inr rfl)
  have etC'T : IsEtaleOver (autImage K ρ (awayE B'' (g1 * g2))) (awayE (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) h') := by
    refine ⟨hC'T.trans hTT', EtaleBaseChange.isEtaleInclusion_of_integral_compositum Bc1' (autImage K ρ (awayE B'' (g1 * g2))) (awayE G h') (awayE (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) h')
      (IntermediateField.adjoin k ((autImage K ρ (awayE B'' (g1 * g2))) : Set E)) etC2'.1 eth'.1 eth'.2
      (fun x hx => IntermediateField.subset_adjoin k _ hx)
      (fun x hx hi => by
        rw [← hC'eq]
        exact mem_normE_of_isIntegral (autImage K ρ (awayE B'' (g1 * g2))) hx (isIntegral_mono_subalgebra (self_le_normE (autImage K ρ (awayE B'' (g1 * g2)))) hi))
      (hC'T.trans hTT') hGh' ?_ ?_⟩
    · intro T' h1 h2
      refine isIntegral_of_mem_adjoin ?_
      rintro y (hy | hy)
      · exact hTint T' (hBC'.trans h1) ((hσG.trans hGG').trans h2) h1 y hy
      · rw [Set.mem_singleton_iff.1 hy]; exact isIntegral_of_mem_subalgebra (h2 hinv)
    · have hsub : (awayE G h' : Set E) ⊆ IntermediateField.adjoin k ((IntermediateField.adjoin k ((autImage K ρ (awayE B'' (g1 * g2))) : Set E) :
          Set E) ∪ awayE G h') := fun z hz => IntermediateField.subset_adjoin k _ (Or.inr hz)
      intro x hx
      refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k ((IntermediateField.adjoin k ((autImage K ρ (awayE B'' (g1 * g2))) : Set E) : Set E) ∪
        awayE G h')).toSubalgebra) ?_) hx
      rintro y (hy | hy)
      · refine mem_of_mem_normE ?_ hy
        intro z hz
        refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k ((IntermediateField.adjoin k ((autImage K ρ (awayE B'' (g1 * g2))) : Set E) : Set E) ∪
          awayE G h')).toSubalgebra) ?_) hz
        rintro w (hw | hw)
        · refine mem_of_mem_normE ?_ hw
          intro u hu
          refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k ((IntermediateField.adjoin k ((autImage K ρ (awayE B'' (g1 * g2))) : Set E) :
            Set E) ∪ awayE G h')).toSubalgebra) ?_) hu
          rintro v (hv | hv)
          · exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ (hBC' hv)))
          · exact hsub (hGG' (hσG hv))
        · exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ hw))
      · rw [Set.mem_singleton_iff.1 hy]; exact hsub hinv
  have etBT : IsEtaleOverAt B (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) (idealSet PP) :=
    ⟨hBfib.trans hfibT, h', hGT hh'G, hh'PP, isEtaleOver_trans etB' etC'T⟩

  have hσBcFG : (autImage K σ (CS.chart c)).FG := hBcn.1.map _
  have hfibFG : (fibreProductNormalization K B (CS.chart c) σ).FG := fg_normE _ (adjoin_union_fg hBn.1 hσBcFG)
  exact ⟨hD B (fibreProductNormalization K B (CS.chart c) σ) (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) hBn.1 hfibFG hBfib etFT P PP hP hPP hPPN etBT,
    hD (autImage K σ (CS.chart c)) (fibreProductNormalization K B (CS.chart c) σ) (normE (Algebra.adjoin k (((fibreProductNormalization K B (CS.chart c) σ) : Set E) ∪ (autImage K ρ (awayE B'' (g1 * g2)))))) hσBcFG hfibFG hσfib etFT P PP hP hPP hPPN etσT⟩

end Main

end Foliation.AllRanks.Global.Stages
