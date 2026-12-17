import Foliation.Curves.Local.Derivations.ChartPartialValidity

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def assignmentBlockData (d : T.Index → Ω × ℝ) (b : Fin T.numBlocks) : BlockData Ω (T.blockLen b) :=
  ⟨fun t => (d ⟨b, t⟩).1, fun t => (d ⟨b, t⟩).2⟩

def assignmentUpdateBlock (d : T.Index → Ω × ℝ) (b : Fin T.numBlocks) (db : BlockData Ω (T.blockLen b)) : T.Index → Ω × ℝ :=
  fun p => if h : p.1 = b then
    (db.center (Fin.cast (congrArg T.blockLen h) p.2), db.radius (Fin.cast (congrArg T.blockLen h) p.2)) else d p

theorem assignmentBlockData_assignmentUpdateBlock_self (d : T.Index → Ω × ℝ) (b : Fin T.numBlocks) (db : BlockData Ω (T.blockLen b)) :
    assignmentBlockData (assignmentUpdateBlock d b db) b = db := by
  cases db
  simp [assignmentBlockData, assignmentUpdateBlock]

theorem assignmentUpdateBlock_of_ne (d : T.Index → Ω × ℝ) (b : Fin T.numBlocks) (db : BlockData Ω (T.blockLen b)) {p : T.Index}
    (hp : p.1 ≠ b) : assignmentUpdateBlock d b db p = d p := by
  simp [assignmentUpdateBlock, hp]

variable (F T) in

def DescendingChartInvariant (Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω) (E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ)
    (cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω)
    (Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b))) (m : ℕ) : Prop :=
  ∃ (d : T.Index → Ω × ℝ) (S : Finset Ω) (Ea Epa : Finset ℝ) (csa : Finset Ω),
    (↑S : Set Ω) ⊆ normLeOneIn (T.stageField F (T.numBlocks - m)) ∧
    (∀ e ∈ Ea, e ∈ divisibleValueGroup K) ∧ (∀ e ∈ Epa, e ∈ divisibleValueGroup K ∧ 0 < e) ∧ (↑csa : Set Ω) ⊆ residueCoordAlgClosure F ∧
    (∀ b : Fin T.numBlocks, T.numBlocks - m ≤ b.val → assignmentBlockData d b ∈ Adm b d ∧ IsBlockData K (T.stageField F b) (T.generator b) (assignmentBlockData d b)) ∧
    (∀ j, T.numBlocks - m ≤ j → j ≤ T.numBlocks → E j d ⊆ Ea ∧ Ep j d ⊆ Epa ∧ cs j d ⊆ csa) ∧
    ∀ c : TowerChart F T, (∀ p : T.Index, T.numBlocks - m ≤ p.1.val → c.dataPairs p = d p) → c.IsBaseChart →
      (∀ e ∈ Ea, e ∈ c.lattice) → (∀ e ∈ Epa, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) → (↑csa : Set Ω) ⊆ c.residueField →
      (∀ p : T.Index, p.1.val < T.numBlocks - m → c.DataValidAt p) → (↑S : Set Ω) ⊆ c.stageRing (T.numBlocks - m) →
      c.IsTowerChart ∧ ∀ j, T.numBlocks - m ≤ j → j ≤ T.numBlocks → (↑(Req j c.dataPairs) : Set Ω) ⊆ c.stageRing j

theorem descendingChartInvariant_zero (Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω) (E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ)
    (cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω)
    (Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)))
    (hDep : ∀ j, DependsOnlyAbove j (Req j) ∧ DependsOnlyAbove j (E j) ∧ DependsOnlyAbove j (Ep j) ∧ DependsOnlyAbove j (cs j))
    (hReq : ∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j))
    (hE : ∀ j d, ∀ e ∈ E j d, e ∈ divisibleValueGroup K) (hEp : ∀ j d, ∀ e ∈ Ep j d, e ∈ divisibleValueGroup K ∧ 0 < e)
    (hcs : ∀ j d, (↑(cs j d) : Set Ω) ⊆ residueCoordAlgClosure F) :
    DescendingChartInvariant F T Req E Ep cs Adm 0 := by
  let d0 : T.Index → Ω × ℝ := fun _ => (0, 0)
  refine ⟨d0, Req T.numBlocks d0, E T.numBlocks d0, Ep T.numBlocks d0, cs T.numBlocks d0, ?_, hE _ _, hEp _ _, hcs _ _, ?_, ?_, ?_⟩
  · simpa using hReq T.numBlocks d0
  · intro b hb; exfalso; have := b.isLt; omega
  · intro j hj1 hj2
    have : j = T.numBlocks := by omega
    subst this
    exact ⟨subset_rfl, subset_rfl, subset_rfl⟩
  · intro c _ hb _ _ _ hok hS
    simp only [Nat.sub_zero] at hok hS
    refine ⟨c.isChart_of_dataValidAt hb fun p => hok p p.1.isLt, fun j hj1 hj2 => ?_⟩
    have : j = T.numBlocks := by omega
    subst this
    have hc : Req T.numBlocks c.dataPairs = Req T.numBlocks d0 :=
      (hDep T.numBlocks).1 _ _ fun p hp => absurd p.1.isLt (by omega)
    rw [hc]; simpa using hS

theorem descendingChartInvariant_succ (h : IsStandardFramedSetup K F) (hD1 : ValueGroupAndRankBounds K F) (hL4 : FiniteSetInBlockRingOfFine K F) (hL5 : BlockRingHenselisationOverHenselianBase K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F)
    (Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω) (E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ)
    (cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω)
    (Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)))
    (hDep : ∀ j, DependsOnlyAbove j (Req j) ∧ DependsOnlyAbove j (E j) ∧ DependsOnlyAbove j (Ep j) ∧ DependsOnlyAbove j (cs j))
    (hReq : ∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j))
    (hE : ∀ j d, ∀ e ∈ E j d, e ∈ divisibleValueGroup K) (hEp : ∀ j d, ∀ e ∈ Ep j d, e ∈ divisibleValueGroup K ∧ 0 < e)
    (hcs : ∀ j d, (↑(cs j d) : Set Ω) ⊆ residueCoordAlgClosure F)
    (hAdmDep : ∀ b : Fin T.numBlocks, DependsOnlyAbove (b.val + 1) (Adm b))
    (hAdmValid : ∀ b d, ∀ db ∈ Adm b d, IsBlockData K (T.stageField F b) (T.generator b) db)
    (hAdmFine : ∀ b d (g0 rho0 : ℝ), 0 < g0 → ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0)
    (m : ℕ) (hm : m < T.numBlocks) (hinv : DescendingChartInvariant F T Req E Ep cs Adm m) :
    DescendingChartInvariant F T Req E Ep cs Adm (m + 1) := by
  classical
  have hF := h.2
  obtain ⟨d, S, Ea, Epa, csa, hS, hEa, hEpa, hcsa, hblk, hsets, hup⟩ := hinv
  set jb := T.numBlocks - (m + 1) with hjbdef
  have hjb : jb < T.numBlocks := by omega
  have hjb1 : T.numBlocks - m = jb + 1 := by omega
  rw [hjb1] at hS hblk hsets hup
  set b : Fin T.numBlocks := ⟨jb, hjb⟩ with hbdef
  have hbv : b.val = jb := rfl
  have hLb : IsBaseField F (T.stageField F jb) := isBaseField_L_of_isTower hF hT jb
  have hBl : IsBreadthBlock K (T.stageField F jb) (T.generator b) := hT b
  have hSL : (↑S : Set Ω) ⊆ normLeOneIn (relAlgClosureAdjoin (T.stageField F jb) (Set.range (T.generator b))) := by
    rw [T.L_succ_of_lt F hjb] at hS; exact hS
  obtain ⟨g0, hg0, rho0, hfine⟩ := hL4 (T.stageField F jb) hLb (T.generator b) hBl S hSL
  obtain ⟨db, hdbA, hdbF⟩ := hAdmFine b d g0 rho0 hg0
  have hdb : IsBlockData K (T.stageField F jb) (T.generator b) db := hAdmValid b d db hdbA
  have hSA : (↑S : Set Ω) ⊆ blockHenselization F (T.stageField F jb) (T.generator b) db := hfine db hdb hdbF
  set d' := assignmentUpdateBlock d b db with hd'def
  have hd'hi : ∀ p : T.Index, jb + 1 ≤ p.1.val → d' p = d p := by
    intro p hp
    refine assignmentUpdateBlock_of_ne d b db fun he => ?_
    have : p.1.val = jb := by rw [he]
    omega
  have hd'b : assignmentBlockData d' b = db := assignmentBlockData_assignmentUpdateBlock_self d b db
  have hAdm' : db ∈ Adm b d' := by
    have := hAdmDep b d' d (fun p hp => hd'hi p hp)
    rw [this]; exact hdbA
  obtain ⟨-, hL5b⟩ := hL5 (T.stageField F jb) hLb (T.generator b) hBl db hdb
  choose! Sh hSh1 hSh2 using fun x (hx : x ∈ S) => hL5b x (hSA hx)

  let Ct : Fin (T.blockLen b) → ℝ := fun t => max 0 (-addValReal (db.center t))
  have hCtG : ∀ t, Ct t ∈ divisibleValueGroup K := by
    intro t
    have hv : -addValReal (db.center t) ∈ divisibleValueGroup K := by
      by_cases ha : db.center t = 0
      · simp [ha, addValReal]
      · exact Submodule.neg_mem _ (hD1.1 _ ha)
    simp only [Ct, max_def]
    split_ifs
    · exact hv
    · exact Submodule.zero_mem _
  let xa : Fin (T.blockLen b) → Ω := fun t => F.valuePow (Ct t) * db.center t
  have hxaOL : ∀ t, xa t ∈ normLeOneIn (T.stageField F jb) := by
    intro t
    refine ⟨(T.stageField F jb).mul_mem (T.L_mono F (Nat.zero_le jb) (xpow_mem_frameFieldAlgClosure hF (hCtG t)))
      (hdb t).1, ?_⟩
    simp only [xa, norm_mul, norm_xpow hF (hCtG t)]
    by_cases ha : db.center t = 0
    · simp [ha]
    · have hpos : 0 < ‖db.center t‖ := norm_pos_iff.2 ha
      have hna : ‖db.center t‖ = Real.exp (-addValReal (db.center t)) := by
        unfold addValReal; rw [neg_neg, Real.exp_log hpos]
      rw [hna, ← Real.exp_add]
      apply Real.exp_le_one_iff.2
      have : -addValReal (db.center t) ≤ Ct t := le_max_right _ _
      linarith
  let Snew : Finset Ω := S.biUnion Sh ∪ Req jb d' ∪ Finset.univ.image xa
  let Ea' : Finset ℝ := Ea ∪ E jb d' ∪ Finset.univ.image db.radius ∪ Finset.univ.image Ct
  let Epa' : Finset ℝ := Epa ∪ Ep jb d'
  let csa' : Finset Ω := csa ∪ cs jb d'
  refine ⟨d', Snew, Ea', Epa', csa', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro x hx
    simp only [Snew, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Set.mem_union,
      Set.mem_iUnion, Finset.mem_coe, Set.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ((⟨y, hy, hxy⟩ | hx) | ⟨t, rfl⟩)
    · exact hSh1 y hy hxy
    · exact hReq jb d' hx
    · exact hxaOL t
  · intro e he
    simp only [Ea', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with (((he | he) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact hEa e he
    · exact hE jb d' e he
    · exact (hdb t).2.1
    · exact hCtG t
  · intro e he
    simp only [Epa', Finset.mem_union] at he
    rcases he with he | he
    · exact hEpa e he
    · exact hEp jb d' e he
  · intro x hx
    simp only [csa', Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
    rcases hx with hx | hx
    · exact hcsa hx
    · exact hcs jb d' hx
  · intro b' hb'
    by_cases hbb : b' = b
    · subst hbb; rw [hd'b]; exact ⟨hAdm', hdb⟩
    · have hge : jb + 1 ≤ b'.val := by
        have : b'.val ≠ jb := fun he => hbb (Fin.ext he)
        omega
      have hpt : ∀ t, d' ⟨b', t⟩ = d ⟨b', t⟩ := fun t => hd'hi _ hge
      have hdBe : assignmentBlockData d' b' = assignmentBlockData d b' := by simp only [assignmentBlockData, hpt]
      have hAe : Adm b' d' = Adm b' d :=
        hAdmDep b' d' d fun p hp => hd'hi p (by omega)
      rw [hdBe, hAe]
      exact hblk b' hge
  · intro j hj1 hj2
    by_cases hj : j = jb
    · subst hj
      refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
      · simp [Ea', he]
      · simp [Epa', he]
      · simp [csa', he]
    · have hge : jb + 1 ≤ j := by omega
      have hag : ∀ p : T.Index, j ≤ p.1.val → d' p = d p := fun p hp => hd'hi p (by omega)
      rw [(hDep j).2.1 d' d hag, (hDep j).2.2.1 d' d hag, (hDep j).2.2.2 d' d hag]
      obtain ⟨h1, h2, h3⟩ := hsets j hge hj2
      refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
      · simp [Ea', h1 he]
      · simp [Epa', h2 he]
      · simp [csa', h3 he]
  ·
    intro c hcd hcb hcEa hcEpa hccsa hcok hcS
    have hcb' : ∀ t, c.dataPairs ⟨b, t⟩ = d' ⟨b, t⟩ := fun t => hcd _ (le_refl jb)
    have hcbd : c.blockData b = db := by
      rw [← hd'b]
      show assignmentBlockData c.dataPairs b = assignmentBlockData d' b
      simp only [assignmentBlockData, hcb']
    have hca : ∀ t, c.center ⟨b, t⟩ = db.center t := fun t => congrFun (congrArg BlockData.center hcbd) t
    have hcr : ∀ t, c.radius ⟨b, t⟩ = db.radius t := fun t => congrFun (congrArg BlockData.radius hcbd) t
    have hSnew : ∀ x ∈ Snew, x ∈ c.stageRing jb := fun x hx => hcS (Finset.mem_coe.2 hx)
    have hokb : ∀ t : Fin (T.blockLen b), c.DataValidAt ⟨b, t⟩ := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · show c.center ⟨b, t⟩ ∈ T.stageField F jb ∧ c.radius ⟨b, t⟩ ∈ divisibleValueGroup K ∧
          ((c.radius ⟨b, t⟩ : ℝ) : EReal) < addVal (T.elemAt ⟨b, t⟩ - c.center ⟨b, t⟩)
        rw [hca, hcr]; exact hdb t
      · rw [hcr]; exact hcEa _ (by simp [Ea'])
      · show c.center ⟨b, t⟩ ∈ c.ringLocalizedMonomial jb
        rw [hca]
        exact c.mem_Rx_of_xpow_mul_mem_R hF hcb (hcEa (Ct t) (by simp [Ea']))
          (hSnew _ (by simp [Snew, xa]))
    have hok1 : ∀ p : T.Index, p.1.val < jb + 1 → c.DataValidAt p := by
      rintro ⟨⟨j, hj⟩, t⟩ hp
      by_cases hj' : j < jb
      · exact hcok _ hj'
      · have : j = jb := by simp at hp; omega
        subst this
        exact hokb t
    obtain ⟨hRsub, hRhens, hRic⟩ :=
      c.R_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed_of_dataValidAt_lt h hD1 hL7 hT hcb jb hjb.le fun p hp => hcok p hp
    have hRsucc : c.stageRing (jb + 1) = henselizationIn k ((c.stageRing jb : Set Ω) ∪ Set.range (db.normalizedCoord F (T.generator b))) := by
      simp only [TowerChart.stageRing, dif_pos hjb]
      rw [← hcbd]
      rfl
    have hSR : (↑S : Set Ω) ⊆ c.stageRing (jb + 1) := by
      intro x hx
      rw [hRsucc]
      refine hSh2 x hx (c.stageRing jb) hRsub hRhens hRic fun z hz => hSnew z ?_
      simp only [Snew, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨x, hx, hz⟩)
    obtain ⟨hchart, hreq⟩ := hup c (fun p hp => (hcd p (by omega)).trans (hd'hi p hp)) hcb
      (fun e he => hcEa e (by simp [Ea', he])) (fun e he => hcEpa e (by simp [Epa', he]))
      (fun x hx => hccsa (by simp [csa', hx])) hok1 hSR
    refine ⟨hchart, fun j hj1 hj2 => ?_⟩
    by_cases hj : j = jb
    · subst hj
      have : Req jb c.dataPairs = Req jb d' := (hDep jb).1 _ _ fun p hp => hcd p hp
      rw [this]
      intro x hx
      exact hSnew x (by simp [Snew, Finset.mem_coe.1 hx])
    · exact hreq j (by omega) hj2

end

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem existsChartWithRequirements (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hD1 : ValueGroupAndRankBounds K F)
    (hL4 : FiniteSetInBlockRingOfFine K F) (hL5 : BlockRingHenselisationOverHenselianBase K F) (hL6 : ExistsBaseWithRequirements K F) (hL7 : ChartRingsRegularHenselisation K F) : ExistsChartWithRequirements K F := by
  haveI := h.1.2.1
  intro T hT Req E Ep cs Adm hDep hReq hE hEp hcs hAdmDep hAdmValid hAdmFine
  have hall : ∀ m ≤ T.numBlocks, DescendingChartInvariant F T Req E Ep cs Adm m := by
    intro m
    induction m with
    | zero => intro _; exact descendingChartInvariant_zero Req E Ep cs Adm hDep hReq hE hEp hcs
    | succ m ih =>
      intro hm
      exact descendingChartInvariant_succ h hD1 hL4 hL5 hL7 hT Req E Ep cs Adm hDep hReq hE hEp hcs hAdmDep
        hAdmValid hAdmFine m (by omega) (ih (by omega))
  obtain ⟨d, S, Ea, Epa, csa, hS, hEa, hEpa, hcsa, hblk, hsets, hup⟩ := hall T.numBlocks le_rfl
  have hz : T.numBlocks - T.numBlocks = 0 := Nat.sub_self _
  rw [hz] at hS hblk hsets hup
  obtain ⟨b0, hb0, hSb, hEb, hEpb, hcsb⟩ := hL6 S Ea Epa csa hS hEa hEpa hcsa
  let c : TowerChart F T := ⟨b0, fun p => (d p).1, fun p => (d p).2⟩
  have hcdat : c.dataPairs = d := rfl
  obtain ⟨hchart, hreq⟩ := hup c (fun p _ => rfl) hb0 hEb hEpb hcsb
    (fun p hp => absurd hp (Nat.not_lt_zero _)) hSb
  refine ⟨c, hchart, fun b => ?_, fun j hj => ⟨hreq j (Nat.zero_le j) hj, ?_, ?_, ?_⟩⟩
  · exact (hblk b (Nat.zero_le _)).1
  · intro e he; exact hEb e ((hsets j (Nat.zero_le j) hj).1 he)
  · intro e he; exact hEpb e ((hsets j (Nat.zero_le j) hj).2.1 he)
  · intro x hx; exact hcsb ((hsets j (Nat.zero_le j) hj).2.2 hx)

end

end Foliation.Curves.Local.Derivations
