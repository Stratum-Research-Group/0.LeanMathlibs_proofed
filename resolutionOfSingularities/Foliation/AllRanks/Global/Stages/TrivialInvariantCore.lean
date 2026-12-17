import Foliation.AllRanks.Global.Stages.StageDataStep
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

universe u v

namespace Foliation.AllRanks.Global.Stages

open Resolution

variable {M : Type*} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M)

lemma invariantList_length : ∀ xs : List M, (Δ.invariantList q xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [DerivationDatum.invariantList, invariantList_length xs]

lemma R_mem_coeffGens (S : Set (M × ℚ)) (G : Set (Fin Δ.rank → M)) (ι : ℚ) (g : M) (hg : (g, (1 : ℚ)) ∈ S) :
    (g, (1 : ℚ)) ∈ Δ.coeffGens G S ι :=
  ⟨g, 1, 0, hg, by simp [DerivationDatum.iteratedActions], by simp, by norm_num⟩

lemma R_gen_mem_S : ∀ xs : List M, ∀ g ∈ Δ.ideal, (g, (1 : ℚ)) ∈ Δ.stageGens q xs
  | [] => fun g hg => ⟨hg, rfl⟩
  | _ :: xs => fun g hg => R_mem_coeffGens Δ _ _ _ g (R_gen_mem_S xs g hg)

lemma mem_rees_one (S : Set (M × ℚ)) (g : M) (hg : (g, (1 : ℚ)) ∈ S) : g ∈ reesOfGens S 1 :=
  Ideal.subset_span ⟨[(g, 1)], by simpa using hg, by simp, by simp⟩

lemma R_mem_Cof (xs : List M) (a : WithTop ℚ) (g : M) (hg : g ∈ Δ.ideal) : g ∈ Δ.stageCoeffRees q xs a 1 :=
  mem_rees_one _ g (R_mem_coeffGens Δ _ _ _ g (R_gen_mem_S Δ q xs g hg))

lemma C_nil_le_R : Δ.stageRees q [] 1 ≤ Δ.ideal := by
  unfold DerivationDatum.stageRees reesOfGens
  rw [Ideal.span_le]
  rintro y ⟨l, hl, hsum, rfl⟩
  cases l with
  | nil => simp at hsum; norm_num at hsum
  | cons p l =>
    have hp := hl p (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons]
    exact Ideal.mul_mem_right _ _ hp.1

lemma act_mul (η : Fin Δ.rank → M) (a b : M) : Δ.action η (a * b) = a * Δ.action η b + b * Δ.action η a := by
  unfold DerivationDatum.action
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

theorem finishedFieldsPreserveKernel_of_stageInvAllOnes (hSd : StageInvAllOnes.{u, v}) : FinishedFieldsPreserveKernel.{u, v} := by
  intro E _ A B _ _ _ ρ n δ cT pi b jB hP hj D0 hA D hS xs hrun
  have hinv := hSd δ cT pi b jB hP hj D0 hA D hS
  have hD : D.Δ.IsLieDatum := hS.1
  have hR : D.Δ.ideal ≤ RingHom.ker D.π := hS.2.2.2.2.2.2.1
  have hloc : ∀ y ∈ RingHom.ker D.π, ∃ u ∉ RingHom.ker D.π, u * y ∈ D.Δ.ideal := hS.2.2.2.2.2.2.2.2.2
  have hPr : (RingHom.ker D.π).IsPrime := RingHom.ker_isPrime _
  have hRL1b : NextOrderAndContactExist'.{v} := AnyUniverse.nextOrderAndContactExist
  have hRL1c : AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{v} := AnyUniverse.stageAlgebraEqInitialOfOrdersEqOne
  have hRL2 : AnyUniverse.InvariantIndependentOfContacts.{v} := AnyUniverse.invariantIndependentOfContacts
  set P := RingHom.ker D.π with hPdef
  have hal : D.Δ.invariantList P xs = List.replicate n 1 := by
    rw [← ((hRL2 D.Δ P hD hPr hR).2 xs hrun).1, hinv]
  have hones : ∀ c ∈ D.Δ.invariantList P xs, c = 1 := by
    rw [hal]; intro c hc; exact List.eq_of_mem_replicate hc
  refine ⟨?_, ?_, ?_⟩
  · rw [← invariantList_length D.Δ P xs, hal, List.length_replicate]
  ·
    have key : ∀ ys : List D.M, D.Δ.IsContactSystem P ys → (∀ c ∈ D.Δ.invariantList P ys, c = 1) → ∀ x ∈ ys, x ∈ D.Δ.ideal := by
      intro ys
      induction ys with
      | nil => intro _ _ x hx; simp at hx
      | cons y ys ih =>
        intro hc h1 x hx
        obtain ⟨hcys, hne, hymem, -⟩ := id hc
        have h1' : ∀ c ∈ D.Δ.invariantList P ys, c = 1 := fun c hc' => h1 c (by
          simp only [DerivationDatum.invariantList]; exact List.mem_append_left _ hc')
        rcases List.mem_cons.mp hx with rfl | hx
        · have hfin : untopOrZero (D.Δ.nextStageInvariant P ys) = 1 := h1 _ (by simp [DerivationDatum.invariantList])
          have haN : D.Δ.nextStageInvariant P ys = 1 := by
            revert hfin hne
            cases D.Δ.nextStageInvariant P ys with
            | top => intro h; exact absurd rfl h
            | coe a => intro _ h; simp [untopOrZero] at h; rw [h]; rfl
          have hmem : x ∈ D.Δ.stageRees P (x :: ys) 1 := by
            have e : D.Δ.stageRees P (x :: ys) = D.Δ.stageCoeffRees P ys (D.Δ.nextStageInvariant P ys) := rfl
            have hr1 : recipWithTop (1 : WithTop ℚ) = 1 := by
              show recipWithTop ((1 : ℚ) : WithTop ℚ) = 1
              simp [recipWithTop]
            have hymem' := hymem
            rw [haN, hr1] at hymem'
            rw [e, haN]
            exact hymem'
          rw [hRL1c D.Δ P hD hPr hR (x :: ys) hc h1 1] at hmem
          exact C_nil_le_R D.Δ P hmem
        · exact ih hcys h1' x hx
    exact key xs hrun.1 hones
  ·
    obtain ⟨hc, haN⟩ := hrun
    have hb := hRL1b D.Δ P hD hPr hR xs hc
    have hstab := hb.2.2.2.2.2.2
    have hnt := (hb.2.2.1 ⊤ (by simp)).mpr (by rw [haN])
    rw [haN] at hstab
    have hRP : ∀ g ∈ D.Δ.ideal, ∀ η ∈ D.Δ.fieldsVanishingOn xs, D.Δ.action η g ∈ P := by
      intro g hg η hη
      obtain ⟨u, hu, hmem⟩ := hstab η hη 1 g (R_mem_Cof D.Δ P xs ⊤ g hg)
      have : u * D.Δ.action η g ∈ P := hnt (1 - recipWithTop ⊤) (by simp [recipWithTop]) hmem
      exact (hPr.mem_or_mem this).resolve_left hu
    intro η hη f hf
    obtain ⟨u, hu, huf⟩ := hloc f hf
    have h1 := hRP _ huf η hη
    rw [act_mul] at h1
    have h2 : f * D.Δ.action η u ∈ P := Ideal.mul_mem_right _ _ hf
    have h3 : u * D.Δ.action η f ∈ P := by
      have := Ideal.sub_mem _ h1 h2
      simpa using this
    exact (hPr.mem_or_mem h3).resolve_left hu

end Foliation.AllRanks.Global.Stages

end
