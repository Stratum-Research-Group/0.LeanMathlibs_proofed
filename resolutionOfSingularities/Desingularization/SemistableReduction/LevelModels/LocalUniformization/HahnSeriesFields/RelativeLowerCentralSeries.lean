import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCoverExistence

open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u

namespace RelativeLowerCentralSeries

variable {G : Type*} [Group G]

structure IsCommutatorTriple (A B C W : Subgroup G) : Prop where
  AW : A ≤ W
  BW : B ≤ W
  CB : C ≤ B
  AB : ∀ a ∈ A, ∀ w ∈ W, ⁅a, w⁆ ∈ B
  BC : ∀ b ∈ B, ∀ w ∈ W, ⁅b, w⁆ ∈ C
  Cn : ∀ w ∈ W, ∀ c ∈ C, w * c * w⁻¹ ∈ C

variable {A B C W : Subgroup G}

lemma mem_of_mul_inv_mem (K : Subgroup G) {p q : G} (h : p * q⁻¹ ∈ K) (hq : q ∈ K) : p ∈ K := by
  simpa using K.mul_mem h hq

lemma right_mem_of_eq_one_of_mul_inv_mem (K : Subgroup G) {p u v : G} (hp : p = 1) (h : p * (u * v)⁻¹ ∈ K) (hu : u ∈ K) :
    v ∈ K := by
  subst hp
  have := K.mul_mem (K.inv_mem hu) (K.inv_mem h)
  simpa using this

lemma mul_inv_mem_trans (K : Subgroup G) {p q r : G} (h : p * q⁻¹ ∈ K) (h' : q * r⁻¹ ∈ K) :
    p * r⁻¹ ∈ K := by
  simpa [mul_assoc] using K.mul_mem h h'

lemma IsCommutatorTriple.commutator_swap_mem (h : IsCommutatorTriple A B C W) {b w : G} (hb : b ∈ B) (hw : w ∈ W) : ⁅w, b⁆ ∈ C := by
  rw [← commutatorElement_inv]
  exact C.inv_mem (h.BC b hb w hw)

lemma IsCommutatorTriple.commutator_congr_left (h : IsCommutatorTriple A B C W) {a a' y : G} (ha' : a' ∈ A) (hy : y ∈ W)
    (haa : a * a'⁻¹ ∈ B) : ⁅a, y⁆ * ⁅a', y⁆⁻¹ ∈ C := by
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ B, a = d * a' := ⟨_, haa, by group⟩
  have hv := h.AB a' ha' y hy
  have e : ⁅d * a', y⁆ * ⁅a', y⁆⁻¹ = ⁅d, ⁅a', y⁆⁆ * (⁅a', y⁆ * ⁅d, y⁆ * ⁅a', y⁆⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e]
  exact C.mul_mem (h.BC d hd _ (h.BW hv)) (h.Cn _ (h.BW hv) _ (h.BC d hd y hy))

lemma IsCommutatorTriple.commutator_mul_left (h : IsCommutatorTriple A B C W) {a b y : G} (ha : a ∈ A) (hb : b ∈ A) (hy : y ∈ W) :
    ⁅a * b, y⁆ * (⁅a, y⁆ * ⁅b, y⁆)⁻¹ ∈ C := by
  have hu := h.AB a ha y hy
  have hv := h.AB b hb y hy
  have e : ⁅a * b, y⁆ * (⁅a, y⁆ * ⁅b, y⁆)⁻¹ = ⁅a, ⁅b, y⁆⁆ * ⁅⁅b, y⁆, ⁅a, y⁆⁆ := by
    simp only [commutatorElement_def]; group
  rw [e]
  exact C.mul_mem (h.commutator_swap_mem hv (h.AW ha)) (h.BC _ hv _ (h.BW hu))

lemma IsCommutatorTriple.commutator_mul_right (h : IsCommutatorTriple A B C W) {a y z : G} (ha : a ∈ A) (hy : y ∈ W) (hz : z ∈ W) :
    ⁅a, y * z⁆ * (⁅a, y⁆ * ⁅a, z⁆)⁻¹ ∈ C := by
  have hu := h.AB a ha y hy
  have hv := h.AB a ha z hz
  have e : ⁅a, y * z⁆ * (⁅a, y⁆ * ⁅a, z⁆)⁻¹ = ⁅a, y⁆ * ⁅y, ⁅a, z⁆⁆ * ⁅a, y⁆⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [e]
  exact h.Cn _ (h.BW hu) _ (h.commutator_swap_mem hv hy)

lemma IsCommutatorTriple.commutator_mem_of_generators (h : IsCommutatorTriple A B C W) {S Y : Set G} {K : Subgroup G} (hW : W = Subgroup.closure Y)
    (hSA : S ⊆ A) (hBA : B ≤ A) (hA : A ≤ Subgroup.closure (S ∪ B)) (hCK : C ≤ K)
    (hK : ∀ s ∈ S, ∀ y ∈ Y, ⁅s, y⁆ ∈ K) : ∀ a ∈ A, ∀ w ∈ W, ⁅a, w⁆ ∈ K := by
  have hsw : ∀ s ∈ S, ∀ w ∈ W, ⁅s, w⁆ ∈ K := by
    intro s hs w hw
    have hw' : w ∈ Subgroup.closure Y := hW ▸ hw
    have hwW : ∀ x ∈ Subgroup.closure Y, x ∈ W := fun x hx => hW ▸ hx
    induction hw' using Subgroup.closure_induction with
    | mem y hy => exact hK s hs y hy
    | one => simp
    | mul y z hy hz iy iz =>
      have := h.commutator_mul_right (hSA hs) (hwW y hy) (hwW z hz)
      exact mem_of_mul_inv_mem K (hCK this) (K.mul_mem (iy (hwW y hy)) (iz (hwW z hz)))
    | inv y hy iy =>
      have := h.commutator_mul_right (hSA hs) (hwW y hy) (W.inv_mem (hwW y hy))
      exact right_mem_of_eq_one_of_mul_inv_mem K (by simp) (hCK this) (iy (hwW y hy))
  intro a ha w hw
  have ha' := hA ha
  have hcA : ∀ x ∈ Subgroup.closure (S ∪ (B : Set G)), x ∈ A := by
    intro x hx
    refine (Subgroup.closure_le A).2 ?_ hx
    rintro t (ht | ht)
    · exact hSA ht
    · exact hBA ht
  induction ha' using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hsw x hx w hw
    · exact hCK (h.BC x hx w hw)
  | one => simp
  | mul x z hx hz ix iz =>
    have := h.commutator_mul_left (hcA x hx) (hcA z hz) hw
    exact mem_of_mul_inv_mem K (hCK this) (K.mul_mem (ix (hcA x hx)) (iz (hcA z hz)))
  | inv x hx ix =>
    have := h.commutator_mul_left (hcA x hx) (A.inv_mem (hcA x hx)) hw
    exact right_mem_of_eq_one_of_mul_inv_mem K (by simp) (hCK this) (ix (hcA x hx))

section

variable {N : Subgroup G}

lemma conj_mem_relativeLowerCentralSeries (hn : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) (j : ℕ) :
    ∀ w ∈ W, ∀ x ∈ relativeLowerCentralSeries N W j, w * x * w⁻¹ ∈ relativeLowerCentralSeries N W j := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    intro w hw
    show ∀ x ∈ ⁅relativeLowerCentralSeries N W j, W⁆, w * x * w⁻¹ ∈ ⁅relativeLowerCentralSeries N W j, W⁆
    rw [Subgroup.commutator_def]
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      rw [conjugate_commutatorElement]
      exact Subgroup.subset_closure
        ⟨_, ih w hw a ha, _, W.mul_mem (W.mul_mem hw hb) (W.inv_mem hw), rfl⟩
    | one => simp
    | mul a b _ _ ia ib =>
      have e : w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) := by group
      rw [e]
      exact Subgroup.mul_mem _ ia ib
    | inv a _ ia =>
      have e : w * a⁻¹ * w⁻¹ = (w * a * w⁻¹)⁻¹ := by group
      rw [e]
      exact Subgroup.inv_mem _ ia

lemma relativeLowerCentralSeries_succ_le (hn : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) (j : ℕ) :
    relativeLowerCentralSeries N W (j + 1) ≤ relativeLowerCentralSeries N W j := by
  refine Subgroup.commutator_le.2 fun a ha w hw => ?_
  have e : ⁅a, w⁆ = a * (w * a⁻¹ * w⁻¹) := by simp only [commutatorElement_def]; group
  rw [e]
  exact Subgroup.mul_mem _ ha (conj_mem_relativeLowerCentralSeries hn j w hw _ (Subgroup.inv_mem _ ha))

lemma relativeLowerCentralSeries_le (hn : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) (j : ℕ) : relativeLowerCentralSeries N W j ≤ N := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (relativeLowerCentralSeries_succ_le hn j).trans ih

lemma isCommutatorTriple_relativeLowerCentralSeries (hNW : N ≤ W) (hn : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) (j : ℕ) :
    IsCommutatorTriple (relativeLowerCentralSeries N W j) (relativeLowerCentralSeries N W (j + 1)) (relativeLowerCentralSeries N W (j + 2)) W where
  AW := (relativeLowerCentralSeries_le hn j).trans hNW
  BW := (relativeLowerCentralSeries_le hn _).trans hNW
  CB := relativeLowerCentralSeries_succ_le hn _
  AB := fun _ ha _ hw => Subgroup.commutator_mem_commutator ha hw
  BC := fun _ ha _ hw => Subgroup.commutator_mem_commutator ha hw
  Cn := conj_mem_relativeLowerCentralSeries hn _

lemma iteratedCommutator_nil (x : G) : iteratedCommutator x [] = x := rfl

lemma iteratedCommutator_concat (x y : G) (l : List G) : iteratedCommutator x (l ++ [y]) = ⁅iteratedCommutator x l, y⁆ := by
  simp [iteratedCommutator, List.foldl_append]

lemma iteratedCommutator_mem_relativeLowerCentralSeries {x : G} (hx : x ∈ N) (l : List G) (hl : ∀ y ∈ l, y ∈ W) :
    iteratedCommutator x l ∈ relativeLowerCentralSeries N W l.length := by
  induction l using List.reverseRecOn with
  | nil => exact hx
  | append_singleton l y ih =>
    rw [iteratedCommutator_concat, List.length_append, List.length_singleton]
    exact Subgroup.commutator_mem_commutator (ih fun z hz => hl z (by simp [hz]))
      (hl y (by simp))

lemma iteratedCommutator_mul (hNW : N ≤ W) (hn : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) {x x' : G} (hx : x ∈ N)
    (hx' : x' ∈ N) (l : List G) (hl : ∀ y ∈ l, y ∈ W) :
    iteratedCommutator (x * x') l * (iteratedCommutator x l * iteratedCommutator x' l)⁻¹ ∈ relativeLowerCentralSeries N W (l.length + 1) := by
  induction l using List.reverseRecOn with
  | nil => simp [iteratedCommutator_nil]
  | append_singleton l y ih =>
    have hl' : ∀ z ∈ l, z ∈ W := fun z hz => hl z (by simp [hz])
    have hy : y ∈ W := hl y (by simp)
    have h := isCommutatorTriple_relativeLowerCentralSeries hNW hn l.length
    have hb := iteratedCommutator_mem_relativeLowerCentralSeries hx l hl'
    have hc := iteratedCommutator_mem_relativeLowerCentralSeries hx' l hl'
    have h1 := h.commutator_congr_left (Subgroup.mul_mem _ hb hc) hy (ih hl')
    have h2 := h.commutator_mul_left hb hc hy
    simp only [iteratedCommutator_concat, List.length_append, List.length_singleton]
    exact mul_inv_mem_trans _ h1 h2

lemma relativeLowerCentralSeries_le_lowerCentralSeries (hNW : N ≤ W) (j : ℕ) :
    relativeLowerCentralSeries N W j ≤ ((⊤ : Subgroup W).lowerCentralSeries j).map W.subtype := by
  induction j with
  | zero =>
    simpa [relativeLowerCentralSeries, Subgroup.lowerCentralSeries_zero, ← MonoidHom.range_eq_map] using hNW
  | succ j ih =>
    have e : ((⊤ : Subgroup W).lowerCentralSeries (j + 1)).map W.subtype =
        ⁅((⊤ : Subgroup W).lowerCentralSeries j).map W.subtype, (⊤ : Subgroup W).map W.subtype⁆ :=
      Subgroup.map_commutator _ _ _
    rw [e]
    refine Subgroup.commutator_mono ih ?_
    simp [← MonoidHom.range_eq_map]

def iteratedCommutators (X Y : Set G) (j : ℕ) : Set G :=
  {g | ∃ x ∈ X, ∃ l : List G, l.length = j ∧ (∀ y ∈ l, y ∈ Y) ∧ iteratedCommutator x l = g}

lemma relativeLowerCentralSeries_le_closure_iteratedCommutators {X Y : Set G} (hN : N = Subgroup.closure X) (hW : W = Subgroup.closure Y)
    (hNW : N ≤ W) (hn : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) (j : ℕ) :
    relativeLowerCentralSeries N W j ≤ Subgroup.closure (iteratedCommutators X Y j ∪ relativeLowerCentralSeries N W (j + 1)) := by
  have hXN : ∀ x ∈ X, x ∈ N := fun x hx => hN ▸ Subgroup.subset_closure hx
  have hYW : ∀ y ∈ Y, y ∈ W := fun y hy => hW ▸ Subgroup.subset_closure hy
  induction j with
  | zero =>
    show N ≤ _
    conv_lhs => rw [hN]
    refine (Subgroup.closure_le _).2 fun x hx => Subgroup.subset_closure (Or.inl ?_)
    exact ⟨x, hx, [], rfl, by simp, rfl⟩
  | succ j ih =>
    refine Subgroup.commutator_le.2 ?_
    refine (isCommutatorTriple_relativeLowerCentralSeries hNW hn j).commutator_mem_of_generators hW ?_ (relativeLowerCentralSeries_succ_le hn j) ih
      (fun c hc => Subgroup.subset_closure (Or.inr hc)) ?_
    · rintro _ ⟨x, hx, l, rfl, hl, rfl⟩
      exact iteratedCommutator_mem_relativeLowerCentralSeries (hXN x hx) l fun y hy => hYW y (hl y hy)
    · rintro _ ⟨x, hx, l, rfl, hl, rfl⟩ y hy
      refine Subgroup.subset_closure (Or.inl ⟨x, hx, l ++ [y], by simp, ?_, iteratedCommutator_concat x y l⟩)
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hl z hz
      · rw [List.mem_singleton.1 hz]; exact hy

end

end RelativeLowerCentralSeries

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RelativeLowerCentralSeries in
theorem existsMultilinearCommutator : ExistsMultilinearCommutator.{u} := by
  intro G _ X Y N W hN hW hNW hn hnil hbot
  classical
  have hex : ∃ n, relativeLowerCentralSeries N W n = ⊥ := by
    obtain ⟨n, hn'⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hnil
    refine ⟨n, le_bot_iff.1 ((relativeLowerCentralSeries_le_lowerCentralSeries hNW n).trans ?_)⟩
    simp [hn']
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hbot ?_
    have := Nat.find_spec hex
    rw [h0] at this
    exact this
  have hm1 : relativeLowerCentralSeries N W (m + 1) = ⊥ := hm ▸ Nat.find_spec hex
  have hm0 : relativeLowerCentralSeries N W m ≠ ⊥ := Nat.find_min hex (by omega)
  refine ⟨m, hm0, hm1, (relativeLowerCentralSeries_le hn m).trans hNW, ?_, fun l hlen hl => ⟨?_, ?_⟩⟩
  · by_contra hno
    refine hm0 (le_bot_iff.1 ((relativeLowerCentralSeries_le_closure_iteratedCommutators hN hW hNW hn m).trans ?_))
    refine (Subgroup.closure_le _).2 ?_
    rintro g (⟨x, hx, l, hlen, hl, rfl⟩ | hg)
    · by_contra hne
      exact hno ⟨x, hx, l, hlen, hl, fun h1 => hne (by simp [h1])⟩
    · rw [hm1] at hg
      exact hg
  · intro x hx
    exact hlen ▸ iteratedCommutator_mem_relativeLowerCentralSeries hx l hl
  · intro x hx x' hx'
    have := iteratedCommutator_mul hNW hn hx hx' l hl
    rw [hlen, hm1, Subgroup.mem_bot] at this
    exact mul_inv_eq_one.1 this

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
