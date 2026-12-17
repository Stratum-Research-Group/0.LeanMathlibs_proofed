import Foliation.AllRanks.Resolution.RunExistenceAndFreeBasis
import Foliation.AllRanks.Resolution.StagesIndependentOfContacts

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.StageComparison

open Resolution

variable {M M' : Type*} [CommRing M] [CommRing M']

section gen
variable (Δ : DerivationDatum M) (Δ' : DerivationDatum M') (φ : M →+* M')

structure StageCorrespondence (q' : Ideal M') (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ))
    (G' : Set (Fin Δ'.rank → M')) (S' : Set (M' × ℚ)) : Prop where
  maps_derivations : ∀ θ ∈ G, ∃ θ' ∈ G', ∀ z, Δ'.action θ' (φ z) = φ (Δ.action θ z)
  lifts_derivations : ∀ θ' ∈ G', ∃ w ∉ q', ∃ n : ℕ, ∃ c : Fin n → M', ∃ ζ : Fin n → Fin Δ.rank → M,
    (∀ i, ζ i ∈ G) ∧ ∀ z, w * Δ'.action θ' (φ z) = ∑ i, c i * φ (Δ.action (ζ i) z)
  maps_gens : ∀ p ∈ S, (φ p.1, p.2) ∈ S'
  gens_memNear_map_rees : ∀ p ∈ S', MemNear q' ((reesOfGens S p.2).map φ) p.1

lemma map_mem_words {G : Set (Fin Δ.rank → M)} {G' : Set (Fin Δ'.rank → M')}
    (fwd : ∀ θ ∈ G, ∃ θ' ∈ G', ∀ z, Δ'.action θ' (φ z) = φ (Δ.action θ z)) (g : M) (m : ℕ) :
    ∀ y ∈ Δ.iteratedActions G g m, φ y ∈ Δ'.iteratedActions G' (φ g) m := by
  induction m with
  | zero =>
    intro y hy
    simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy ⊢
    rw [hy]
  | succ m ih =>
    intro y hy
    simp only [DerivationDatum.iteratedActions, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨θ, hθ, z, hz, rfl⟩ := hy
    obtain ⟨θ', hθ', h⟩ := fwd θ hθ
    exact ⟨θ', hθ', φ z, ih z hz, (h z).symm⟩

lemma map_mem_coeffGens {G : Set (Fin Δ.rank → M)} {G' : Set (Fin Δ'.rank → M')} {S : Set (M × ℚ)}
    {S' : Set (M' × ℚ)} (fwd : ∀ θ ∈ G, ∃ θ' ∈ G', ∀ z, Δ'.action θ' (φ z) = φ (Δ.action θ z))
    (gen : ∀ p ∈ S, (φ p.1, p.2) ∈ S') (ι : ℚ) :
    ∀ p ∈ Δ.coeffGens G S ι, (φ p.1, p.2) ∈ Δ'.coeffGens G' S' ι := by
  rintro p ⟨g, b, m, hgb, hy, hp2, hpos⟩
  exact ⟨φ g, b, m, gen _ hgb, map_mem_words Δ Δ' φ fwd g m _ hy, hp2, hpos⟩

lemma map_rees_le_rees {T : Set (M × ℚ)} {T' : Set (M' × ℚ)} (h : ∀ p ∈ T, (φ p.1, p.2) ∈ T')
    (e : ℚ) : (reesOfGens T e).map φ ≤ reesOfGens T' e := by
  rw [Ideal.map_le_iff_le_comap, reesOfGens, Ideal.span_le]
  rintro _ ⟨l, hl, he, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap]
  refine Ideal.subset_span ⟨l.map (fun p => (φ p.1, p.2)), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    exact h p0 (hl p0 hp0)
  · simpa [List.map_map, Function.comp_def] using he
  · simp [List.map_map, Function.comp_def, map_list_prod]

lemma memNear_map_rees_of_mem_rees {q' : Ideal M'} [hq' : q'.IsPrime] {T : Set (M × ℚ)} {T' : Set (M' × ℚ)}
    (h : ∀ p ∈ T', MemNear q' ((reesOfGens T p.2).map φ) p.1) (e : ℚ) :
    ∀ y ∈ reesOfGens T' e, MemNear q' ((reesOfGens T e).map φ) y := by
  have key : ∀ l : List (M' × ℚ), (∀ p ∈ l, p ∈ T') →
      MemNear q' ((reesOfGens T (l.map Prod.snd).sum).map φ) (l.map Prod.fst).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, List.prod_nil]
      exact memNear_of_mem (by rw [rees_eq_top_of_nonpos T (le_refl (0 : ℚ)), Ideal.map_top]; trivial)
    | cons p l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      obtain ⟨u, hu, hup⟩ := h p (hl p (by simp))
      obtain ⟨v, hv, hvl⟩ := ih fun p' hp' => hl p' (by simp [hp'])
      refine ⟨u * v, fun hh => (hq'.mem_or_mem hh).elim hu hv, ?_⟩
      have e1 : u * v * (p.1 * (l.map Prod.fst).prod) = (u * p.1) * (v * (l.map Prod.fst).prod) := by
        ring
      rw [e1]
      have hm : (reesOfGens T p.2).map φ * (reesOfGens T (l.map Prod.snd).sum).map φ ≤
          (reesOfGens T (p.2 + (l.map Prod.snd).sum)).map φ := by
        rw [← Ideal.map_mul]; exact Ideal.map_mono (rees_mul_le T _ _)
      exact hm (Ideal.mul_mem_mul hup hvl)
  intro y hy
  have hy' : y ∈ Ideal.span {y | ∃ l : List (M' × ℚ), (∀ p ∈ l, p ∈ T') ∧
      e ≤ (l.map Prod.snd).sum ∧ y = (l.map Prod.fst).prod} := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hle, rfl⟩ := hy
    exact memNear_mono (Ideal.map_mono (rees_le_rees_of_le T hle)) (key l hl)
  | zero => exact memNear_zero
  | add y z _ _ hy hz => exact memNear_add hy hz
  | smul c y _ hy => rw [smul_eq_mul]; exact memNear_mul_left c hy

lemma act_mem_map_of_hasDegree {K : ℚ → Ideal M} (hK : Antitone K) {ι : ℚ} (hι : 0 ≤ ι)
    {G : Set (Fin Δ.rank → M)} (hG : ∀ ζ ∈ G, Δ.HasDegree K ζ ι) {θ' : Fin Δ'.rank → M'} {w : M'} {n : ℕ}
    {c : Fin n → M'} {ζ : Fin n → Fin Δ.rank → M} (hζ : ∀ i, ζ i ∈ G)
    (hw : ∀ z, w * Δ'.action θ' (φ z) = ∑ i, c i * φ (Δ.action (ζ i) z)) (e : ℚ) :
    ∀ z' ∈ (K e).map φ, w * Δ'.action θ' z' ∈ (K (e - ι)).map φ := by
  have hle : (K e).map φ ≤ (K (e - ι)).map φ := Ideal.map_mono (hK (by linarith))
  intro z' hz'
  have hz'' : z' ∈ Ideal.span (φ '' (K e : Set M)) := hz'
  clear hz'
  induction hz'' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    rw [hw]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (hG _ (hζ i) e k hk))
  | zero => rw [act_zero_right, mul_zero]; exact Ideal.zero_mem _
  | add y z _ _ hy hz => rw [act_add_right, mul_add]; exact Ideal.add_mem _ hy hz
  | smul a y hy0 hy =>
    rw [smul_eq_mul, act_mul_right, mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ hy
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hle hy0))

lemma act_memNear_map_of_hasDegree {q' : Ideal M'} [hq' : q'.IsPrime] {K : ℚ → Ideal M} (hK : Antitone K) {ι : ℚ}
    (hι : 0 ≤ ι) {G : Set (Fin Δ.rank → M)} (hG : ∀ ζ ∈ G, Δ.HasDegree K ζ ι) {θ' : Fin Δ'.rank → M'}
    {w : M'} (hwq : w ∉ q') {n : ℕ} {c : Fin n → M'} {ζ : Fin n → Fin Δ.rank → M} (hζ : ∀ i, ζ i ∈ G)
    (hw : ∀ z, w * Δ'.action θ' (φ z) = ∑ i, c i * φ (Δ.action (ζ i) z)) (e : ℚ) (y' : M')
    (hy : MemNear q' ((K e).map φ) y') : MemNear q' ((K (e - ι)).map φ) (Δ'.action θ' y') := by
  obtain ⟨v, hv, hvy⟩ := hy
  have h1 := act_mem_map_of_hasDegree Δ Δ' φ hK hι hG hζ hw e _ hvy
  have hle : (K e).map φ ≤ (K (e - ι)).map φ := Ideal.map_mono (hK (by linarith))
  refine ⟨w * v * v, ?_, ?_⟩
  · intro h
    rcases hq'.mem_or_mem h with h | h
    · rcases hq'.mem_or_mem h with h | h
      · exact hwq h
      · exact hv h
    · exact hv h
  · have e1 : w * v * v * Δ'.action θ' y' =
        v * (w * Δ'.action θ' (v * y')) - (w * Δ'.action θ' v) * (v * y') := by
      rw [act_mul_right]; ring
    rw [e1]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ (hle hvy))

variable {Δ Δ' φ}

lemma words_memNear_map {q' : Ideal M'} [hq' : q'.IsPrime] {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)}
    {G' : Set (Fin Δ'.rank → M')} {S' : Set (M' × ℚ)} (hC : StageCorrespondence Δ Δ' φ q' G S G' S')
    {K : ℚ → Ideal M} (hK : Antitone K) {ι : ℚ} (hι : 0 ≤ ι) (hG : ∀ ζ ∈ G, Δ.HasDegree K ζ ι)
    (g' : M') (b : ℚ) (hg : MemNear q' ((K b).map φ) g') (m : ℕ) :
    ∀ y' ∈ Δ'.iteratedActions G' g' m, MemNear q' ((K (b - m * ι)).map φ) y' := by
  induction m with
  | zero =>
    intro y hy
    simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy
    rw [hy]; simpa using hg
  | succ m ih =>
    intro y hy
    simp only [DerivationDatum.iteratedActions, Set.mem_ofPred_eq] at hy
    obtain ⟨θ', hθ', z, hz, rfl⟩ := hy
    obtain ⟨w, hwq, n, c, ζ, hζ, hw⟩ := hC.lifts_derivations θ' hθ'
    have := act_memNear_map_of_hasDegree Δ Δ' φ hK hι hG hwq hζ hw _ z (ih z hz)
    have e1 : b - ((m + 1 : ℕ) : ℚ) * ι = b - m * ι - ι := by push_cast; ring
    rw [e1]; exact this

lemma coeffGens_memNear_map {q' : Ideal M'} [hq' : q'.IsPrime] {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)}
    {G' : Set (Fin Δ'.rank → M')} {S' : Set (M' × ℚ)} (hC : StageCorrespondence Δ Δ' φ q' G S G' S')
    (hS : PositiveDegreeGens S) {ι : ℚ} (hι : 0 ≤ ι) :
    ∀ p ∈ Δ'.coeffGens G' S' ι, MemNear q' ((reesOfGens (Δ.coeffGens G S ι) p.2).map φ) p.1 := by
  rintro p ⟨g', b', m, hgb, hy, hp2, -⟩
  rw [hp2]
  have hg0 : MemNear q' ((reesOfGens S b').map φ) g' := hC.gens_memNear_map_rees (g', b') hgb
  have hg : MemNear q' ((reesOfGens (Δ.coeffGens G S ι) b').map φ) g' :=
    memNear_mono (Ideal.map_mono (rees_mono (ContactStages.subset_coeffGens_of_positiveDegreeGens Δ G hS ι) b')) hg0
  have hG : ∀ ζ ∈ G, Δ.HasDegree (reesOfGens (Δ.coeffGens G S ι)) ζ ι := fun ζ hζ => ContactStages.hasDegree_rees_coeffGens Δ S hι hζ
  exact words_memNear_map hC (rees_antitone (Δ.coeffGens G S ι)) hι hG g' b' hg m p.1 hy

theorem coeffGens_maps_and_memNear_map {q' : Ideal M'} [hq' : q'.IsPrime] {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)}
    {G' : Set (Fin Δ'.rank → M')} {S' : Set (M' × ℚ)} (hC : StageCorrespondence Δ Δ' φ q' G S G' S')
    (hS : PositiveDegreeGens S) {ι : ℚ} (hι : 0 ≤ ι) :
    (∀ p ∈ Δ.coeffGens G S ι, (φ p.1, p.2) ∈ Δ'.coeffGens G' S' ι) ∧
    (∀ p ∈ Δ'.coeffGens G' S' ι, MemNear q' ((reesOfGens (Δ.coeffGens G S ι) p.2).map φ) p.1) :=
  ⟨map_mem_coeffGens Δ Δ' φ hC.maps_derivations hC.maps_gens ι, coeffGens_memNear_map hC hS hι⟩

lemma orderRatios_subset_orderRatios {q : Ideal M} {q' : Ideal M'} {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)}
    {G' : Set (Fin Δ'.rank → M')} {S' : Set (M' × ℚ)} (hC : StageCorrespondence Δ Δ' φ q' G S G' S')
    (hq : q'.comap φ = q) : Δ.orderRatios G S q ⊆ Δ'.orderRatios G' S' q' := by
  rintro ρ ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, rfl⟩
  refine ⟨φ g, b, m, hC.maps_gens _ hgb, ⟨φ y, map_mem_words Δ Δ' φ hC.maps_derivations g m y hy, ?_⟩, rfl⟩
  intro h; apply hyq; rw [← hq]; exact Ideal.mem_comap.mpr h

lemma exists_word_not_mem_of_word_not_mem {q : Ideal M} {q' : Ideal M'} [hq' : q'.IsPrime] {G : Set (Fin Δ.rank → M)}
    {S : Set (M × ℚ)} {G' : Set (Fin Δ'.rank → M')} {S' : Set (M' × ℚ)}
    (hC : StageCorrespondence Δ Δ' φ q' G S G' S') (hq : q'.comap φ = q) (hS : PositiveDegreeGens S) {g' : M'} {b' : ℚ}
    {m : ℕ} (hgb : (g', b') ∈ S') {y' : M'} (hy : y' ∈ Δ'.iteratedActions G' g' m) (hyq : y' ∉ q')
    {ι : ℚ} (hι : 0 ≤ ι) (hlt : m * ι < b') :
    ∃ g b, ∃ k : ℕ, (g, b) ∈ S ∧ (∃ y ∈ Δ.iteratedActions G g k, y ∉ q) ∧ k * ι < b := by
  have hN := coeffGens_memNear_map hC hS hι (y', b' - m * ι) ⟨g', b', m, hgb, hy, rfl, by linarith⟩
  obtain ⟨v, hv, hvy⟩ := hN
  by_contra hno
  have hT : ∀ p ∈ Δ.coeffGens G S ι, p.1 ∈ q := by
    rintro p ⟨g, b, k, hgb0, hy0, hp2, hpos⟩
    by_contra hpq
    exact hno ⟨g, b, k, hgb0, ⟨p.1, hy0, hpq⟩, by rw [hp2] at hpos; linarith⟩
  have h1 := rees_le_of_forall_gen_mem _ q hT (e := b' - m * ι) (by linarith)
  have hmap : (reesOfGens (Δ.coeffGens G S ι) (b' - m * ι)).map φ ≤ q' := by
    rw [Ideal.map_le_iff_le_comap, hq]; exact h1
  exact (hq'.mem_or_mem (hmap hvy)).elim hv hyq

theorem nextInvariant_eq_nextInvariant {q : Ideal M} {q' : Ideal M'} [hq' : q'.IsPrime] {G : Set (Fin Δ.rank → M)}
    {S : Set (M × ℚ)} {G' : Set (Fin Δ'.rank → M')} {S' : Set (M' × ℚ)}
    (hC : StageCorrespondence Δ Δ' φ q' G S G' S') (hq : q'.comap φ = q) (hS : PositiveDegreeGens S) (hS' : PositiveDegreeGens S')
    (hd : Δ.orderRatios G S q = ∅ ∨ ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ) :
    Δ'.nextInvariant G' S' q' = Δ.nextInvariant G S q := by
  rcases hd with he | ⟨ρ, hρ⟩
  · rw [ContactStages.nextInvariant_eq_top_of_orderRatios_eq_empty Δ he, ContactStages.nextInvariant_eq_top_of_orderRatios_eq_empty Δ']
    ext ρ'
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨g', b', m, hgb, ⟨y', hy, hyq⟩, -⟩
    obtain ⟨g, b, k, hgb0, hw, -⟩ :=
      exists_word_not_mem_of_word_not_mem hC hq hS hgb hy hyq (le_refl 0) (by simpa using hS' _ hgb)
    have hmem : ((k : ℚ) / b) ∈ Δ.orderRatios G S q := ⟨g, b, k, hgb0, hw, rfl⟩
    rw [he] at hmem; exact hmem
  · rw [ContactStages.nextInvariant_eq_of_isLeast Δ hρ, ContactStages.nextInvariant_eq_of_isLeast Δ' (ρ := ρ)]
    refine ⟨orderRatios_subset_orderRatios hC hq hρ.1, ?_⟩
    rintro ρ' ⟨g', b', m, hgb, ⟨y', hy, hyq⟩, rfl⟩
    by_contra hlt
    push_neg at hlt
    have hb' : 0 < b' := hS' _ hgb
    have hρ0 : 0 ≤ (m : ℚ) / b' := by positivity
    have hρpos : 0 < ρ := lt_of_le_of_lt hρ0 hlt
    have hml : (m : ℚ) < ρ * b' := by rwa [div_lt_iff₀ hb'] at hlt
    obtain ⟨g, b, k, hgb0, hw, hk⟩ := exists_word_not_mem_of_word_not_mem hC hq hS hgb hy hyq (ι := 1 / ρ)
      (by positivity) (by rw [mul_one_div, div_lt_iff₀ hρpos]; linarith)
    have hb : 0 < b := hS _ hgb0
    have hmem : ((k : ℚ) / b) ∈ Δ.orderRatios G S q := ⟨g, b, k, hgb0, hw, rfl⟩
    have h2 := hρ.2 hmem
    rw [le_div_iff₀ hb] at h2
    rw [mul_one_div, div_lt_iff₀ hρpos] at hk
    nlinarith

theorem filtrationEqAt_rees_map {q' : Ideal M'} [hq' : q'.IsPrime] {T : Set (M × ℚ)} {T' : Set (M' × ℚ)}
    (h1 : ∀ p ∈ T, (φ p.1, p.2) ∈ T') (h2 : ∀ p ∈ T', MemNear q' ((reesOfGens T p.2).map φ) p.1) :
    FiltrationEqAt q' (reesOfGens T') (fun e => (reesOfGens T e).map φ) :=
  ⟨fun e y hy => memNear_map_rees_of_mem_rees φ h2 e y hy, fun e y hy => memNear_of_mem (map_rees_le_rees φ h1 e hy)⟩

end gen

lemma filtrationLeAt_trans {q : Ideal M} [hq : q.IsPrime] {A B C : ℚ → Ideal M} (h1 : FiltrationLeAt q A B)
    (h2 : FiltrationLeAt q B C) : FiltrationLeAt q A C := fun e y hy => by
  obtain ⟨u, hu, huy⟩ := h1 e y hy
  obtain ⟨v, hv, hv'⟩ := h2 e _ huy
  exact ⟨v * u, fun h => (hq.mem_or_mem h).elim hv hu, by rw [mul_assoc]; exact hv'⟩

lemma filtrationEqAt_trans {q : Ideal M} [q.IsPrime] {A B C : ℚ → Ideal M} (h1 : FiltrationEqAt q A B)
    (h2 : FiltrationEqAt q B C) : FiltrationEqAt q A C :=
  ⟨filtrationLeAt_trans h1.1 h2.1, filtrationLeAt_trans h2.2 h1.2⟩

lemma filtrationEqAt_symm {q : Ideal M} {A B : ℚ → Ideal M} (h : FiltrationEqAt q A B) : FiltrationEqAt q B A := ⟨h.2, h.1⟩

lemma filtrationLeAt_map (φ : M →+* M') {q : Ideal M} {q' : Ideal M'} [hq' : q'.IsPrime]
    (hq : q'.comap φ = q) {A B : ℚ → Ideal M} (h : FiltrationLeAt q A B) :
    FiltrationLeAt q' (fun e => (A e).map φ) (fun e => (B e).map φ) := by
  intro e y hy
  have hy' : y ∈ Ideal.span (φ '' (A e : Set M)) := hy
  show MemNear q' ((B e).map φ) y
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨u, hu, hua⟩ := h e a ha
    refine ⟨φ u, fun h' => hu ?_, ?_⟩
    · rw [← hq]; exact Ideal.mem_comap.mpr h'
    · rw [← map_mul]; exact Ideal.mem_map_of_mem φ hua
  | zero => exact memNear_zero
  | add y z _ _ hy hz => exact memNear_add hy hz
  | smul c y _ hy => rw [smul_eq_mul]; exact memNear_mul_left c hy

lemma filtrationEqAt_map (φ : M →+* M') {q : Ideal M} {q' : Ideal M'} [q'.IsPrime]
    (hq : q'.comap φ = q) {A B : ℚ → Ideal M} (h : FiltrationEqAt q A B) :
    FiltrationEqAt q' (fun e => (A e).map φ) (fun e => (B e).map φ) :=
  ⟨filtrationLeAt_map φ hq h.1, filtrationLeAt_map φ hq h.2⟩

end Foliation.AllRanks.Resolution.StageComparison
