import Desingularization.HenselianFunctions.TranslationDynamics
universe u
namespace Desingularization.HenselianFunctions
namespace DiscDynamics

variable {Pt S : Type u} [AddCommGroup S] (X : TranslationDynamics Pt S)

theorem level_subset_of_le {a b : ℕ} (h : b ≤ a) : X.Lev a ⊆ X.Lev b := by
  induction a, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem translate_mem_level {n l : ℕ} (hl : l < 6) (hn : l + 1 ≤ n) {s : S} (hs : s ∈ X.small) {Q : Pt}
    (hQ : Q ∈ X.Lev n) : X.Θ s Q ∈ X.Lev l :=
  X.Θ_lev l hl s hs Q (level_subset_of_le X hn hQ)

theorem translateInv_mem_level {n l : ℕ} (hl : l < 6) (hn : l + 1 ≤ n) {s : S} (hs : s ∈ X.small) {Q : Pt}
    (hQ : Q ∈ X.Lev n) : X.Θi s Q ∈ X.Lev l :=
  X.Θi_lev l hl s hs Q (level_subset_of_le X hn hQ)

theorem mem_small_of_tiny_sub {c c' : S} (hc : c ∈ X.small) (h : c - c' ∈ X.tiny) : c' ∈ X.small := by
  have := X.small.sub_mem hc (X.tiny_le h)
  simpa using this

theorem sub_mem_tiny_symm {c c' : S} (h : c - c' ∈ X.tiny) : c' - c ∈ X.tiny := by
  have := X.tiny.neg_mem h
  rwa [neg_sub] at this

theorem translate_inj_of_mem_level_two {c : S} (hc : c ∈ X.small) {Q Q' : Pt} (hQ : Q ∈ X.Lev 2) (hQ' : Q' ∈ X.Lev 2)
    (h : X.Θ c Q = X.Θ c Q') : Q = Q' :=
  calc Q = X.Θi c (X.Θ c Q) := (X.Θi_Θ c hc Q hQ).symm
    _ = X.Θi c (X.Θ c Q') := by rw [h]
    _ = Q' := X.Θi_Θ c hc Q' hQ'

theorem mem_level_and_sameBall_of_mem_disc {P P' : Pt} {t : S} (hE : X.E0 P) (hg : X.Gen P t) (h : P' ∈ X.disc P t) :
    P' ∈ X.Lev 5 ∧ X.b1 (X.Θ t P) (X.Θ t P') := by
  obtain ⟨Q', hQ', rfl⟩ := h
  have ht := X.gen_small _ _ hg
  have hQL := X.b1_lev _ _ (X.gen_E1 P t hE hg) hQ'
  refine ⟨translateInv_mem_level X (by omega) (by omega) ht hQL, ?_⟩
  rw [X.Θ_Θi t ht Q' (level_subset_of_le X (by omega) hQL)]
  exact hQ'

theorem mem_disc_of_sameBall {P P' : Pt} {t : S} (ht : t ∈ X.small) (hP : P' ∈ X.Lev 2)
    (h : X.b1 (X.Θ t P) (X.Θ t P')) : P' ∈ X.disc P t :=
  ⟨X.Θ t P', h, X.Θi_Θ t ht P' hP⟩

theorem self_mem_disc {P : Pt} {t : S} (hE : X.E0 P) (hg : X.Gen P t) : P ∈ X.disc P t :=
  mem_disc_of_sameBall X (X.gen_small _ _ hg) (level_subset_of_le X (by omega) (X.E0_lev P hE)) (X.b1_equiv.refl _)

theorem sameBall_translate_translate_add_of_tiny_sub {P P' : Pt} {t c c' : S} (hE : X.E1 (X.Θ t P)) (ht : t ∈ X.small)
    (hc : X.Gen (X.Θ t P) c) (hcc : c - c' ∈ X.tiny) (hP : P' ∈ X.Lev 3)
    (hb : X.b1 (X.Θ t P) (X.Θ t P')) : X.b1 (X.Θ c (X.Θ t P)) (X.Θ (t + c') P') :=
  X.b1_ball _ _ _ (X.gen_E1' _ c hE hc) (X.ball_translate_mapsTo _ c c' _ hE hc hcc hb)
    (X.close_add t ht c' (mem_small_of_tiny_sub X (X.gen_small _ _ hc) hcc) P' hP)

theorem sameBall_translate_add_of_tiny_sub {P P' : Pt} {t c c' : S} (hE : X.E0 P) (hg : X.Gen P t)
    (hc : X.Gen (X.Θ t P) c) (hcc : c - c' ∈ X.tiny) (hP : P' ∈ X.Lev 3)
    (hb : X.b1 (X.Θ t P) (X.Θ t P')) : X.b1 (X.Θ (t + c) P) (X.Θ (t + c') P') := by
  have ht := X.gen_small _ _ hg
  have hE1 := X.gen_E1 P t hE hg
  have hPL : P ∈ X.Lev 3 := level_subset_of_le X (by omega) (X.E0_lev P hE)
  have a := sameBall_translate_translate_add_of_tiny_sub X hE1 ht hc (c' := c) (by simp) hPL (X.b1_equiv.refl _)
  exact X.b1_equiv.trans (X.b1_equiv.symm a) (sameBall_translate_translate_add_of_tiny_sub X hE1 ht hc hcc hP hb)

theorem mem_disc_of_isGeneric_translate {P P' : Pt} {s t : S} (hE : X.E0 P) (hg : X.Gen P s)
    (hc : X.Gen (X.Θ s P) (t - s)) (h : P' ∈ X.disc P s) : P' ∈ X.disc P t := by
  obtain ⟨hP, hb⟩ := mem_level_and_sameBall_of_mem_disc X hE hg h
  have a := sameBall_translate_add_of_tiny_sub X hE hg hc (c' := t - s) (by simp) (level_subset_of_le X (by omega) hP) hb
  have e : s + (t - s) = t := by abel
  rw [e] at a
  have ht : t ∈ X.small := by
    have := X.small.add_mem (X.gen_small _ _ hg) (X.gen_small _ _ hc)
    rwa [e] at this
  exact mem_disc_of_sameBall X ht (level_subset_of_le X (by omega) hP) a

theorem disc_eq_of_isGeneric {P : Pt} {s s' : S} (hE : X.E0 P) (hg : X.Gen P s) (hg' : X.Gen P s') :
    X.disc P s = X.disc P s' := by
  obtain ⟨t, ht, a1, a2, a3⟩ := X.gen_third P s s' hE hg hg'
  obtain ⟨t', ht', b1, b2, b3⟩ := X.gen_third P s' s hE hg' hg
  apply Set.Subset.antisymm
  · intro P' h
    exact mem_disc_of_isGeneric_translate X hE ht' b3 (mem_disc_of_isGeneric_translate X hE hg b2 h)
  · intro P' h
    exact mem_disc_of_isGeneric_translate X hE ht a3 (mem_disc_of_isGeneric_translate X hE hg' a2 h)

theorem sameBall_translate_of_mem_disc_of_tiny_sub {P P' : Pt} {s s' : S} (hE : X.E0 P) (hg : X.Gen P s)
    (hss : s - s' ∈ X.tiny) (h : P' ∈ X.disc P s) : X.b1 (X.Θ s P) (X.Θ s' P') := by
  obtain ⟨t, ht, a1, a2, a3⟩ := X.gen_third P s s' hE hg (X.gen_cls P s s' hg hss)
  obtain ⟨hP, hb⟩ := mem_level_and_sameBall_of_mem_disc X hE ht (mem_disc_of_isGeneric_translate X hE hg a1 h)
  have hcc : (s - t) - (s' - t) ∈ X.tiny := by
    have e : (s - t) - (s' - t) = s - s' := by abel
    rwa [e]
  have a := sameBall_translate_add_of_tiny_sub X hE ht a3 hcc (level_subset_of_le X (by omega) hP) hb
  have e1 : t + (s - t) = s := by abel
  have e2 : t + (s' - t) = s' := by abel
  rwa [e1, e2] at a

theorem mem_disc_of_sameBall_of_tiny_sub {P P' : Pt} {g g' : S} (hE : X.E0 P) (hg : X.Gen P g)
    (hgg : g - g' ∈ X.tiny) (hP : P' ∈ X.Lev 4) (hb : X.b1 (X.Θ g P) (X.Θ g' P')) :
    P' ∈ X.disc P g := by
  obtain ⟨t, ht, a1, a2, a3⟩ := X.gen_third P g g' hE hg (X.gen_cls P g g' hg hgg)
  have hts := X.gen_small _ _ ht
  have hE1 := X.gen_E1 P t hE ht
  have hPL : P ∈ X.Lev 3 := level_subset_of_le X (by omega) (X.E0_lev P hE)
  have hcc : (g - t) - (g' - t) ∈ X.tiny := by
    have e : (g - t) - (g' - t) = g - g' := by abel
    rwa [e]
  have e1 : t + (g - t) = g := by abel
  have e2 : t + (g' - t) = g' := by abel
  have hc's := mem_small_of_tiny_sub X (X.gen_small _ _ a3) hcc
  have a := sameBall_translate_translate_add_of_tiny_sub X hE1 hts a3 (c' := g - t) (by simp) hPL (X.b1_equiv.refl _)
  rw [e1] at a
  have a' := X.b1_equiv.trans a hb
  obtain ⟨Q1, q1, q2⟩ := X.ball_translate_surjOn _ (g - t) (g' - t) _ hE1 a3 hcc a'
  have hcl := X.close_add t hts _ hc's P' (level_subset_of_le X (by omega) hP)
  rw [e2, ← q2] at hcl
  have hb1 := X.ball_translate_mapsTo _ (g - t) (g' - t) _ hE1 a3 hcc q1
  have hb2 := X.b1_ball _ _ _ (X.gen_E1' _ _ hE1 a3) hb1 (X.close_symm _ _ hcl)
  obtain ⟨Q2, r1, r2⟩ := X.ball_translate_surjOn _ (g - t) (g' - t) _ hE1 a3 hcc hb2
  have hQ2 := X.b1_lev _ _ hE1 r1
  have hΘ : X.Θ t P' ∈ X.Lev 2 := translate_mem_level X (by omega) (by omega) hts hP
  have e3 := translate_inj_of_mem_level_two X hc's (level_subset_of_le X (by omega) hQ2) hΘ r2
  rw [e3] at r1
  have hin := mem_disc_of_sameBall X hts (level_subset_of_le X (by omega) hP) r1
  rwa [disc_eq_of_isGeneric X hE ht hg] at hin

theorem sameBall_of_close_of_close_isAdmissiblePoint {Q Q₀ Q' Q'' : Pt} (h₀ : X.E1 Q₀) (hc : X.Close Q Q₀)
    (hb : X.b1 Q Q') (hc' : X.Close Q' Q'') : X.b1 Q Q'' := by
  have a : X.b1 Q₀ Q := X.b1_ball _ _ _ h₀ (X.b1_equiv.refl _) (X.close_symm _ _ hc)
  have b : X.b1 Q₀ Q'' := X.b1_ball _ _ _ h₀ (X.b1_equiv.trans a hb) hc'
  exact X.b1_equiv.trans (X.b1_equiv.symm a) b

section
variable {P : Pt} (Y : DiscParametrization X P)

theorem close_shift_translate_coord (hE : X.E0 P) : X.Close (X.Θ Y.c' (X.Θ (Y.lc P) P)) (X.Θ (Y.lc P + Y.c') P) :=
  X.close_add _ (Y.lc_small P (level_subset_of_le X (by omega) (X.E0_lev P hE))) _ Y.c'_small P
    (level_subset_of_le X (by omega) (X.E0_lev P hE))

theorem sameBall_shift_translate_coord (hE : X.E0 P) :
    X.b1 (X.Θ Y.c' (X.Θ (Y.lc P) P)) (X.Θ (Y.lc P + Y.c') P) :=
  X.b1_equiv.symm (X.b1_ball _ _ _ (X.gen_E1 P _ hE Y.c'_gen) (X.b1_equiv.refl _)
    (X.close_symm _ _ (close_shift_translate_coord X Y hE)))

theorem sameBall_shift_translate_of_close (hE : X.E0 P) {Q' Q'' : Pt} (hb : X.b1 (X.Θ Y.c' (X.Θ (Y.lc P) P)) Q')
    (hc : X.Close Q' Q'') : X.b1 (X.Θ Y.c' (X.Θ (Y.lc P) P)) Q'' :=
  sameBall_of_close_of_close_isAdmissiblePoint X (X.gen_E1 P _ hE Y.c'_gen) (close_shift_translate_coord X Y hE) hb hc

theorem translateInv_coord_mem_disc (hE : X.E0 P) {Q : Pt} (hQ : Q ∈ Y.V) : X.Θi (Y.lc Q) Q ∈ X.disc P (Y.lc P + Y.c') := by
  have hQL := Y.v_lev Q hQ
  have hσ := Y.lc_small Q (level_subset_of_le X (by omega) hQL)
  have hP' : X.Θi (Y.lc Q) Q ∈ X.Lev 5 := translateInv_mem_level X (by omega) (by omega) hσ hQL
  have hcl := X.close_add _ hσ _ Y.c'_small _ (level_subset_of_le X (by omega) hP')
  rw [X.Θ_Θi _ hσ Q (level_subset_of_le X (by omega) hQL)] at hcl
  have a := sameBall_shift_translate_of_close X Y hE (Y.v_into Q hQ) hcl
  have a2 := X.b1_equiv.trans (X.b1_equiv.symm (sameBall_shift_translate_coord X Y hE)) a
  refine mem_disc_of_sameBall_of_tiny_sub X hE Y.c'_gen ?_ (level_subset_of_le X (by omega) hP') a2
  have e : (Y.lc P + Y.c') - (Y.lc Q + Y.c') = Y.lc P - Y.lc Q := by abel
  rw [e]
  exact sub_mem_tiny_symm X (Y.lc_V Q hQ)

theorem exists_mem_ball_of_mem_disc (hE : X.E0 P) {P' : Pt} (h : P' ∈ X.disc P (Y.lc P + Y.c')) :
    ∃ Q ∈ Y.V, X.Θi (Y.lc Q) Q = P' := by
  obtain ⟨hP, hb⟩ := mem_level_and_sameBall_of_mem_disc X hE Y.c'_gen h
  have hgs := X.gen_small _ _ Y.c'_gen
  have hP1 : P' ∈ X.Lev 1 := level_subset_of_le X (by omega) hP
  have ht := Y.lc_b1 _ _ Y.c'_gen hb
  rw [Y.lc_Θ _ hgs P' hP1] at ht
  have hσ := Y.lc_small P' hP1
  have hgg : (Y.lc P + Y.c') - (Y.lc P' + Y.c') ∈ X.tiny := by
    have e : (Y.lc P + Y.c') - (Y.lc P' + Y.c') = Y.lc P - Y.lc P' := by abel
    rw [e]
    exact sub_mem_tiny_symm X ht
  have a := X.b1_equiv.trans (sameBall_shift_translate_coord X Y hE) (sameBall_translate_of_mem_disc_of_tiny_sub X hE Y.c'_gen hgg h)
  have hcl := X.close_add _ hσ _ Y.c'_small _ (level_subset_of_le X (by omega) hP)
  have b := sameBall_shift_translate_of_close X Y hE a (X.close_symm _ _ hcl)
  obtain ⟨Q, hQ, q⟩ := Y.v_onto _ b
  have hQL := Y.v_lev Q hQ
  have hΘ : X.Θ (Y.lc P') P' ∈ X.Lev 2 := translate_mem_level X (by omega) (by omega) hσ hP
  have e := translate_inj_of_mem_level_two X Y.c'_small (level_subset_of_le X (by omega) hQL) hΘ q
  refine ⟨Q, hQ, ?_⟩
  rw [e, Y.lc_Θ _ hσ P' hP1, X.Θi_Θ _ hσ P' (level_subset_of_le X (by omega) hP)]

end

section
variable (Y : CompatibleBijection X)

theorem sameBall_toFun_translate_of_mem_disc {P P' : Pt} {s t₀ t : S} (hE : X.E0 P) (hs : s ∈ X.small) (hg : X.Gen P t₀)
    (hk : P' ∈ X.disc P t₀) (hpsi : Y.Psi P' s t) (ht : t₀ - t ∈ X.tiny) :
    X.b1 (Y.φ (X.Θ t₀ P)) (X.Θ s (Y.φ P')) := by
  have hE1 := X.gen_E1 P t₀ hE hg
  have hP := (mem_level_and_sameBall_of_mem_disc X hE hg hk).1
  have hts := mem_small_of_tiny_sub X (X.gen_small _ _ hg) ht
  have hcl := Y.close P' (level_subset_of_le X (by omega) hP) s hs t hts hpsi
  have a := (Y.gsφ _ _ hE1 (sameBall_translate_of_mem_disc_of_tiny_sub X hE hg ht hk)).1
  exact X.b1_ball _ _ _ (Y.φ_E1 _ hE1).1 a (X.close_symm _ _ hcl)

theorem sameBall_invFun_translate_of_mem_disc {Q Z : Pt} {s₀ s t : S} (hE : X.E0 Q) (hts : t ∈ X.small) (hg : X.Gen Q s₀)
    (hk : Z ∈ X.disc Q s₀) (hpsi : Y.Psi (Y.φi Z) s t) (hss : s₀ - s ∈ X.tiny) :
    X.b1 (Y.φi (X.Θ s₀ Q)) (X.Θ t (Y.φi Z)) := by
  have hE1 := X.gen_E1 Q s₀ hE hg
  have hZ := (mem_level_and_sameBall_of_mem_disc X hE hg hk).1
  have hs := mem_small_of_tiny_sub X (X.gen_small _ _ hg) hss
  have hφ : Y.φi Z ∈ X.Lev 4 := (Y.φ_lev 4 (by omega) Z hZ).2
  have hcl := Y.close _ (level_subset_of_le X (by omega) hφ) s hs t hts hpsi
  rw [(Y.φi_φ Z (level_subset_of_le X (by omega) hZ)).2] at hcl
  have a := X.b1_ball _ _ _ hE1 (sameBall_translate_of_mem_disc_of_tiny_sub X hE hg hss hk) hcl
  have b := (Y.gsφ _ _ hE1 a).2
  rwa [(Y.φi_φ _ (translate_mem_level X (by omega) (by omega) hts hφ)).1] at b

theorem toFun_mem_disc {P P' : Pt} {s₁ s' : S} (hE : X.E0 P) (hg₁ : X.Gen P s₁) (h : P' ∈ X.disc P s₁)
    (hg' : X.Gen (Y.φ P) s') : Y.φ P' ∈ X.disc (Y.φ P) s' := by
  obtain ⟨s, t₀, g1, g2, g3, g4⟩ := Y.solve P hE
  have hk : P' ∈ X.disc P t₀ := by rwa [← disc_eq_of_isGeneric X hE hg₁ g2]
  obtain ⟨t, ht1, ht2⟩ := g4 P' hk
  have hs := X.gen_small _ _ g1
  have a := sameBall_toFun_translate_of_mem_disc X Y hE hs g2 hk ht1 ht2
  have a0 := sameBall_toFun_translate_of_mem_disc X Y hE hs g2 (self_mem_disc X hE g2) g3 (t := t₀) (by simp)
  have hb := X.b1_equiv.trans (X.b1_equiv.symm a0) a
  have hm : Y.φ P' ∈ X.Lev 4 := (Y.φ_lev 4 (by omega) P' (mem_level_and_sameBall_of_mem_disc X hE hg₁ h).1).1
  rw [← disc_eq_of_isGeneric X (Y.φ_E0 P hE).1 g1 hg']
  exact mem_disc_of_sameBall X hs (level_subset_of_le X (by omega) hm) hb

theorem invFun_mem_disc {Q Z : Pt} {s₁ s' : S} (hE : X.E0 Q) (hg₁ : X.Gen Q s₁) (h : Z ∈ X.disc Q s₁)
    (hg' : X.Gen (Y.φi Q) s') : Y.φi Z ∈ X.disc (Y.φi Q) s' := by
  obtain ⟨s₀, t, g1, g2, g3, g4⟩ := Y.solve_inv Q hE
  have hk : Z ∈ X.disc Q s₀ := by rwa [← disc_eq_of_isGeneric X hE hg₁ g1]
  obtain ⟨s, hs1, hs2⟩ := g4 Z hk
  have hts := X.gen_small _ _ g2
  have a := sameBall_invFun_translate_of_mem_disc X Y hE hts g1 hk hs1 hs2
  have a0 := sameBall_invFun_translate_of_mem_disc X Y hE hts g1 (self_mem_disc X hE g1) g3 (s := s₀) (by simp)
  have hb := X.b1_equiv.trans (X.b1_equiv.symm a0) a
  have hm : Y.φi Z ∈ X.Lev 4 := (Y.φ_lev 4 (by omega) Z (mem_level_and_sameBall_of_mem_disc X hE hg₁ h).1).2
  rw [← disc_eq_of_isGeneric X (Y.φ_E0 Q hE).2 g2 hg']
  exact mem_disc_of_sameBall X hts (level_subset_of_le X (by omega) hm) hb

end

end DiscDynamics

open Desingularization.HenselianFunctions.DiscDynamics

theorem disc_independent_of_param : DiscIndependentOfParam.{u} := by
  intro Pt S _ X
  exact ⟨fun P s s' hE hg hg' => disc_eq_of_isGeneric X hE hg hg', fun P s s' P' hE hg hss h => sameBall_translate_of_mem_disc_of_tiny_sub X hE hg hss h,
    fun P s s' P' hE hg hss hP hb => mem_disc_of_sameBall_of_tiny_sub X hE hg hss hP hb,
    fun P s P' hE hg h => (mem_level_and_sameBall_of_mem_disc X hE hg h).1⟩

theorem disc_eq_image_of_ball : DiscEqImageOfBall.{u} := by
  intro Pt S _ X P Y hE s hg
  rw [← disc_eq_of_isGeneric X hE Y.c'_gen hg]
  apply Set.Subset.antisymm
  · rintro _ ⟨Q, hQ, rfl⟩
    exact translateInv_coord_mem_disc X Y hE hQ
  · intro P' h
    obtain ⟨Q, hQ, e⟩ := exists_mem_ball_of_mem_disc X Y hE h
    exact ⟨Q, hQ, e⟩

theorem disc_stable_under_bijection : DiscStableUnderBijection.{u} := by
  intro Pt S _ X Y P s P' hE hg h
  exact ⟨fun s' hg' => toFun_mem_disc X Y hE hg h hg', fun s' hg' => invFun_mem_disc X Y hE hg h hg'⟩

theorem disc_descent : DiscDescent.{u} := by
  intro Pt S _ X A P s Q hE hg hQ hA hcl
  have hE1 := X.gen_E1 P s hE hg
  constructor
  · intro h
    exact X.b1_ball _ _ _ hE1 (mem_level_and_sameBall_of_mem_disc X hE hg h).2 hcl
  · intro h
    exact mem_disc_of_sameBall X (X.gen_small _ _ hg) (level_subset_of_le X (by omega) hA)
      (X.b1_ball _ _ _ hE1 h (X.close_symm _ _ hcl))

end Desingularization.HenselianFunctions
