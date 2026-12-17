import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogGerm.Basic

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logLiftO_nakayama {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {N N' : Ideal R} (h : N ≤ N' ⊔ maximalIdeal R * N) : N ≤ N' :=
  Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian N)
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) h

theorem logLiftO_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I : Ideal R} (hle : I ≤ maximalIdeal R) (h : maximalIdeal R ≤ I ⊔ maximalIdeal R ^ 2) :
    I = maximalIdeal R :=
  le_antisymm hle (logLiftO_nakayama (by rwa [pow_two] at h))

theorem logLiftO_maximalIdeal_minimalPrimes {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≤ maximalIdeal R) (hrad : maximalIdeal R ≤ I.radical) :
    maximalIdeal R ∈ I.minimalPrimes :=
  ⟨⟨(maximalIdeal.isMaximal R).isPrime, hI⟩, fun q hq _ =>
    hrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).2 hq.2)⟩

theorem logLiftO_reduction_independent {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} (hdim : ringKrullDim R = n) (t : Fin n → R)
    (ht : ∀ i, t i ∈ maximalIdeal R)
    (hred : ∃ M : ℕ, maximalIdeal R ^ (M + 1) = Ideal.span (Set.range t) * maximalIdeal R ^ M)
    (c : Fin n → R) (hc : ∑ i, c i * t i ∈ maximalIdeal R ^ 2) : ∀ i, c i ∈ maximalIdeal R := by
  classical
  intro k
  by_contra hk
  obtain ⟨M, hM⟩ := hred
  have hu : IsUnit (c k) := by
    by_contra hu
    exact hk ((mem_maximalIdeal _).2 hu)
  set J' : Ideal R := Ideal.span (t '' {i | i ≠ k}) with hJ'
  have htk : t k ∈ J' ⊔ maximalIdeal R ^ 2 := by
    have hsplit : ∑ i, c i * t i = c k * t k + ∑ i ∈ Finset.univ.erase k, c i * t i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    have hrest : ∑ i ∈ Finset.univ.erase k, c i * t i ∈ J' :=
      Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨i, Finset.ne_of_mem_erase hi, rfl⟩)
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have : t k = v * (∑ i, c i * t i) - v * ∑ i ∈ Finset.univ.erase k, c i * t i := by
      rw [hsplit, mul_add, ← mul_assoc, hv, one_mul, add_sub_cancel_right]
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hc))
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hrest))
  have hspan : Ideal.span (Set.range t) ≤ J' ⊔ maximalIdeal R ^ 2 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hik : i = k
    · subst hik; exact htk
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, hik, rfl⟩)
  have hle : maximalIdeal R ^ (M + 1) ≤ J' * maximalIdeal R ^ M ⊔
      maximalIdeal R * maximalIdeal R ^ (M + 1) := by
    calc maximalIdeal R ^ (M + 1) = Ideal.span (Set.range t) * maximalIdeal R ^ M := hM
      _ ≤ (J' ⊔ maximalIdeal R ^ 2) * maximalIdeal R ^ M := Ideal.mul_mono_left hspan
      _ = J' * maximalIdeal R ^ M ⊔ maximalIdeal R * maximalIdeal R ^ (M + 1) := by
        rw [Ideal.sup_mul]
        congr 1
        ring
  have h1 : maximalIdeal R ^ (M + 1) ≤ J' * maximalIdeal R ^ M := logLiftO_nakayama hle
  have h2 : maximalIdeal R ^ (M + 1) ≤ J' := h1.trans Ideal.mul_le_left
  have hJm : J' ≤ maximalIdeal R := Ideal.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact ht i)
  have hrad : maximalIdeal R ≤ J'.radical := fun y hy =>
    ⟨M + 1, h2 (Ideal.pow_mem_pow hy _)⟩
  have hmin := logLiftO_maximalIdeal_minimalPrimes hJm hrad
  have hfin : (t '' {i | i ≠ k}).Finite := Set.toFinite _
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span hfin hmin
  have hcard : (t '' {i | i ≠ k}).ncard ≤ n - 1 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_eq_toFinset_card' ]
    simp [Finset.filter_ne', Finset.card_erase_of_mem]
  have hht : (maximalIdeal R).height = n := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at this
    exact_mod_cast this
  have hn : 0 < n := Fin.pos k
  have : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hht ▸ hh.trans (by exact_mod_cast hcard)
  have := (ENat.coe_le_coe.1 this)
  omega

theorem logLiftO_exists_subfamily {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {m k : ℕ} (x : Fin m → R) (z : Fin k → R) (E : Ideal R) (hE : E ≤ maximalIdeal R)
    (hx : ∀ i, x i ∈ maximalIdeal R)
    (hspan : Ideal.span (Set.range x ∪ Set.range z) ⊔ E = maximalIdeal R)
    (hz : ∀ c : Fin k → R, ∑ j, c j * z j ∈ maximalIdeal R ^ 2 ⊔ E → ∀ j, c j ∈ maximalIdeal R) :
    ∃ (m' : ℕ) (σ : Fin m' → Fin m), Function.Injective σ ∧
      Ideal.span (Set.range (x ∘ σ) ∪ Set.range z) ⊔ E = maximalIdeal R ∧
      ∀ (α : Fin m' → R) (c : Fin k → R),
        ∑ i, α i * x (σ i) + ∑ j, c j * z j ∈ maximalIdeal R ^ 2 ⊔ E →
          (∀ i, α i ∈ maximalIdeal R) ∧ ∀ j, c j ∈ maximalIdeal R := by
  classical
  let P : Finset (Fin m) → Prop := fun T =>
    Ideal.span (x '' (T : Set (Fin m)) ∪ Set.range z) ⊔ E = maximalIdeal R
  have hPu : P Finset.univ := by
    simp only [P, Finset.coe_univ, Set.image_univ]
    exact hspan
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hPu⟩⟩
  have hPT : P T := (Finset.mem_filter.1 hT).2
  let σ : Fin T.card → Fin m := fun i => T.orderEmbOfFin rfl i
  have hσ : Function.Injective σ := (T.orderEmbOfFin rfl).injective
  have hrange : Set.range (x ∘ σ) = x '' (T : Set (Fin m)) := by
    rw [Set.range_comp]
    congr 1
    exact Finset.range_orderEmbOfFin T rfl
  have hzm : ∀ j, z j ∈ maximalIdeal R := fun j => hspan ▸
    Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  refine ⟨T.card, σ, hσ, by rw [hrange]; exact hPT, fun α c hsum => ?_⟩
  have hα : ∀ i, α i ∈ maximalIdeal R := by
    intro i
    by_contra hi
    have hu : IsUnit (α i) := by
      by_contra hu
      exact hi ((mem_maximalIdeal _).2 hu)
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    set T' := T.erase (σ i) with hT'
    set I' : Ideal R := Ideal.span (x '' (T' : Set (Fin m)) ∪ Set.range z) ⊔ E with hI'
    have hrest : ∑ i' ∈ Finset.univ.erase i, α i' * x (σ i') + ∑ j, c j * z j ∈ I' := by
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun i' hi' => ?_) (Ideal.sum_mem _ fun j _ => ?_)
      · refine Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.subset_span (Or.inl
          ⟨σ i', ?_, rfl⟩)))
        rw [hT', Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
        exact ⟨Finset.orderEmbOfFin_mem T rfl i', fun h => Finset.ne_of_mem_erase hi' (hσ h)⟩
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
    have hsplit : ∑ i', α i' * x (σ i') + ∑ j, c j * z j =
        α i * x (σ i) + (∑ i' ∈ Finset.univ.erase i, α i' * x (σ i') + ∑ j, c j * z j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    have hxi : x (σ i) ∈ I' ⊔ maximalIdeal R ^ 2 := by
      have : x (σ i) = v * (∑ i', α i' * x (σ i') + ∑ j, c j * z j) -
          v * (∑ i' ∈ Finset.univ.erase i, α i' * x (σ i') + ∑ j, c j * z j) := by
        rw [hsplit, mul_add, ← mul_assoc, hv, one_mul, add_sub_cancel_right]
      rw [this]
      refine Ideal.sub_mem _ ?_ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hrest))
      have h2 := Ideal.mul_mem_left _ v hsum
      rcases Submodule.mem_sup.1 h2 with ⟨a1, ha1, a2, ha2, h12⟩
      rw [← h12]
      exact Ideal.add_mem _ (Ideal.mem_sup_right ha1) (Ideal.mem_sup_left (Ideal.mem_sup_right ha2))
    have hI'le : I' ≤ maximalIdeal R := by
      refine sup_le (Ideal.span_le.2 ?_) hE
      rintro _ (⟨i', -, rfl⟩ | ⟨j, rfl⟩)
      · exact hx i'
      · exact hzm j
    have hPT' : P T' := by
      refine logLiftO_eq_maximalIdeal hI'le (le_of_eq_of_le hPT.symm ?_)
      refine sup_le (Ideal.span_le.2 ?_) (le_sup_of_le_left le_sup_right)
      rintro _ (⟨i', hi', rfl⟩ | ⟨j, rfl⟩)
      · by_cases h : i' = σ i
        · subst h; exact hxi
        · refine Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨i', ?_, rfl⟩)))
          rw [hT', Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
          exact ⟨hi', h⟩
      · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
    have hcard := hmin T' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPT'⟩)
    have : T'.card < T.card := Finset.card_erase_lt_of_mem (Finset.orderEmbOfFin_mem T rfl i)
    omega
  refine ⟨hα, hz c ?_⟩
  have hxs : ∑ i, α i * x (σ i) ∈ maximalIdeal R ^ 2 := by
    rw [pow_two]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hα i) (hx (σ i))
  have : ∑ j, c j * z j = (∑ i, α i * x (σ i) + ∑ j, c j * z j) - ∑ i, α i * x (σ i) := by ring
  rw [this]
  exact Ideal.sub_mem _ hsum (Ideal.mem_sup_left hxs)

section Valuations

variable {R : Type*} [CommRing R]

theorem logLiftO_val_prod (v : RealValuation R) {ι : Type*} (S : Finset ι) (f : ι → R)
    (n : ι → ℕ) (b : ι → ℝ) (hb : ∀ k ∈ S, ((b k : ℝ) : WithTop ℝ) ≤ v (f k)) :
    ((∑ k ∈ S, (n k : ℝ) * b k : ℝ) : WithTop ℝ) ≤ v (∏ k ∈ S, f k ^ n k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [RealValuation.apply_one]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, RealValuation.apply_mul, WithTop.coe_add]
    refine add_le_add ?_ (ih fun k hk => hb k (Finset.mem_insert_of_mem hk))
    rw [AddValuation.map_pow, ← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right (hb a (Finset.mem_insert_self a S)) _

theorem logLiftO_append_iff (v : RealValuation R) {a s : ℕ} (Y : Fin a → R) (e : Fin s → R)
    (w : Fin a → ℝ) (ε : Fin s → ℝ) (r : ℝ) :
    (∀ k, ((Fin.append w ε k * r : ℝ) : WithTop ℝ) ≤ v (Fin.append Y e k)) ↔
      (∀ j, ((w j * r : ℝ) : WithTop ℝ) ≤ v (Y j)) ∧ ∀ j, ((ε j * r : ℝ) : WithTop ℝ) ≤ v (e j) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simpa using h (Fin.castAdd s j)
    · simpa using h (Fin.natAdd a j)
  · rintro ⟨h1, h2⟩ k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa using h1 j
    · simpa using h2 j

variable [IsLocalRing R]

theorem logLiftO_val_logFiltration {s m a : ℕ} {e : Fin s → R} (v : RealValuation R)
    (h0 : ∀ y, 0 ≤ v y) (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hx : ∀ i, (ρ : WithTop ℝ) ≤ v (x i))
    (hY : ∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y j))
    (he : ∀ j, ((ε j * ρ : ℝ) : WithTop ℝ) ≤ v (e j)) (r : ℝ) {g : R}
    (hg : g ∈ logFiltration (e := e) x Y w ε r) : ((r * ρ : ℝ) : WithTop ℝ) ≤ v g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, γ, hw, rfl⟩ := hg
    rw [RealValuation.apply_mul, RealValuation.apply_mul]
    have h1 := logLiftO_val_prod v Finset.univ x α (fun _ => ρ) (fun i _ => hx i)
    have h2 := logLiftO_val_prod v Finset.univ Y β (fun j => (w j : ℝ) * ρ) (fun j _ => hY j)
    have h3 := logLiftO_val_prod v Finset.univ e γ (fun j => ε j * ρ) (fun j _ => he j)
    refine le_trans ?_ (add_le_add (add_le_add h1 h2) h3)
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    have e1 : ∑ k, (α k : ℝ) * ρ + ∑ k, (β k : ℝ) * ((w k : ℝ) * ρ) + ∑ k, (γ k : ℝ) * (ε k * ρ) =
        (∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j) * ρ := by
      simp only [add_mul, Finset.sum_mul, mul_assoc]
    rw [e1]
    exact mul_le_mul_of_nonneg_right hw hρ
  | zero => rw [RealValuation.apply_zero]; exact le_top
  | add g g' _ _ h h' => exact le_trans (le_min h h') (RealValuation.min_le_apply_add v g g')
  | smul c g _ h =>
    rw [smul_eq_mul, RealValuation.apply_mul]
    calc ((r * ρ : ℝ) : WithTop ℝ) = 0 + ((r * ρ : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ v c + v g := add_le_add (h0 c) h

theorem logLiftO_val_lt_of_mem_mul (v : RealValuation R) (hm : ∀ y ∈ maximalIdeal R, 0 < v y)
    {I : Ideal R} {l : ℝ} (hI : ∀ g ∈ I, (l : WithTop ℝ) ≤ v g) {δ : R}
    (hδ : δ ∈ maximalIdeal R * I) : (l : WithTop ℝ) < v δ := by
  refine Submodule.mul_induction_on hδ (fun c hc g hg => ?_)
    (fun a b ha hb => lt_of_lt_of_le (lt_min ha hb) (RealValuation.min_le_apply_add v a b))
  · rw [RealValuation.apply_mul]
    have h1 := hm c hc
    have h2 := hI g hg
    rcases eq_or_ne (v g) ⊤ with hg' | hg'
    · rw [hg', add_top]; exact WithTop.coe_lt_top l
    rcases eq_or_ne (v c) ⊤ with hc' | hc'
    · rw [hc', top_add]; exact WithTop.coe_lt_top l
    obtain ⟨c', hc''⟩ := WithTop.ne_top_iff_exists.1 hc'
    obtain ⟨g', hg''⟩ := WithTop.ne_top_iff_exists.1 hg'
    rw [← hc''] at h1 ⊢
    rw [← hg''] at h2 ⊢
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have h3 : (0 : ℝ) < c' := by exact_mod_cast h1
    have h4 : l ≤ g' := by exact_mod_cast h2
    linarith

end Valuations

section Perturb

def logLiftOReal (t : WithTop ℝ) : ℝ :=
  if h : t = ⊤ then 0 else Classical.choose (WithTop.ne_top_iff_exists.1 h)

theorem logLiftOReal_spec {t : WithTop ℝ} (h : t ≠ ⊤) : ((logLiftOReal t : ℝ) : WithTop ℝ) = t := by
  unfold logLiftOReal
  rw [dif_neg h]
  exact Classical.choose_spec (WithTop.ne_top_iff_exists.1 h)

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem logLiftO_level_perturb [IsReduced R] [IsNoetherianRing R] {s m a : ℕ} (e : Fin s → R)
    (x0 x1 : Fin m → R) (Y0 Y1 : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (hw : ∀ j, 0 < w j) (hε : ∀ j, 0 ≤ ε j) (he : ∀ j, e j ∈ maximalIdeal R)
    (hY1 : ∀ j, Y1 j ∈ maximalIdeal R)
    (hx0 : ∀ i, x0 i ∈ valuativeLevel (Fin.append Y0 e) (Fin.append (fun j => (w j : ℝ)) ε) 1)
    (hdx : ∀ i, x1 i - x0 i ∈ maximalIdeal R * logFiltration (e := e) x0 Y0 w ε 1)
    (hdY : ∀ j, Y1 j - Y0 j ∈ maximalIdeal R * logFiltration (e := e) x0 Y0 w ε (w j))
    (i : Fin m) :
    x1 i ∈ valuativeLevel (Fin.append Y1 e) (Fin.append (fun j => (w j : ℝ)) ε) 1 := by
  classical
  have hz : ∀ k, Fin.append Y1 e k ∈ maximalIdeal R := fun k =>
    Fin.addCases (fun j => by simpa using hY1 j) (fun j => by simpa using he j) k
  have hω : ∀ k, 0 ≤ Fin.append (fun j => (w j : ℝ)) ε k := fun k =>
    Fin.addCases (fun j => by simpa using (show (0 : ℝ) < w j by exact_mod_cast hw j).le)
      (fun j => by simpa using hε j) k
  rw [logLevel_iff_centred _ hz _ hω]
  intro v hv h0 hm t ht hvt
  obtain ⟨hvY1, hve⟩ := (logLiftO_append_iff v Y1 e _ ε t).1 hvt
  have hwR : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast hw j
  rw [one_mul]
  by_contra hlt
  rw [not_le] at hlt

  let Cx : Finset ℝ := (Finset.univ.filter fun i => v (x1 i) ≠ ⊤).image fun i => logLiftOReal (v (x1 i))
  let CY : Finset ℝ := (Finset.univ.filter fun j => v (Y0 j) ≠ ⊤).image
    fun j => logLiftOReal (v (Y0 j)) / (w j : ℝ)
  let C : Finset ℝ := insert t (Cx ∪ CY)
  have hCne : C.Nonempty := ⟨t, Finset.mem_insert_self _ _⟩
  set ρ := C.min' hCne with hρdef
  have hρt : ρ ≤ t := C.min'_le t (Finset.mem_insert_self _ _)
  have huntop : ∀ y : R, v y ≠ ⊤ → ((logLiftOReal (v y) : ℝ) : WithTop ℝ) = v y := fun y hy =>
    logLiftOReal_spec hy
  have hnn : ∀ y : R, v y ≠ ⊤ → 0 ≤ logLiftOReal (v y) := fun y hy => by
    have := h0 y
    rw [← huntop y hy] at this
    exact_mod_cast this
  have hρx : ∀ i, (ρ : WithTop ℝ) ≤ v (x1 i) := by
    intro i
    by_cases hi : v (x1 i) = ⊤
    · rw [hi]; exact le_top
    · rw [← huntop _ hi, WithTop.coe_le_coe]
      exact C.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))
  have hρY : ∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y0 j) := by
    intro j
    by_cases hj : v (Y0 j) = ⊤
    · rw [hj]; exact le_top
    · rw [← huntop _ hj, WithTop.coe_le_coe]
      have := C.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)))
      rw [← hρdef, le_div_iff₀ (hwR j)] at this
      linarith
  have hρ0 : 0 ≤ ρ := by
    have hmem := C.min'_mem hCne
    rw [← hρdef] at hmem
    rcases Finset.mem_insert.1 hmem with h | h
    · rw [h]; exact ht
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 h
      rw [← hi']
      exact hnn _ (Finset.mem_filter.1 hi).2
    · obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
      rw [← hj']
      exact div_nonneg (hnn _ (Finset.mem_filter.1 hj).2) (hwR j).le
  have hxtop : v (x1 i) ≠ ⊤ := ne_top_of_lt hlt
  have hρlt : ρ < t := by
    have h1 : ρ ≤ logLiftOReal (v (x1 i)) :=
      C.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxtop⟩, rfl⟩)))
    have h2 : logLiftOReal (v (x1 i)) < t := by
      rw [← huntop _ hxtop] at hlt
      exact_mod_cast hlt
    linarith
  have hve' : ∀ j, ((ε j * ρ : ℝ) : WithTop ℝ) ≤ v (e j) := fun j =>
    le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left hρt (hε j))) (hve j)
  have hx0val : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' ≤ t →
      (∀ j, (((w j : ℝ) * ρ' : ℝ) : WithTop ℝ) ≤ v (Y0 j)) → ∀ i', (ρ' : WithTop ℝ) ≤ v (x0 i') := by
    intro ρ' h0' h1' hY' i'
    have := hx0 i' v hv h0 ρ' h0' ((logLiftO_append_iff v Y0 e _ ε ρ').2 ⟨hY', fun j =>
      le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left h1' (hε j))) (hve j)⟩)
    simpa using this
  have hx0ρ := hx0val ρ hρ0 hρt hρY
  have hFF : ∀ r : ℝ, ∀ g ∈ logFiltration (e := e) x0 Y0 w ε r, ((r * ρ : ℝ) : WithTop ℝ) ≤ v g :=
    fun r g hg => logLiftO_val_logFiltration v h0 x0 Y0 w ε hρ0 hx0ρ hρY hve' r hg
  have hdY' : ∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) < v (Y1 j - Y0 j) := fun j =>
    logLiftO_val_lt_of_mem_mul v hm (hFF (w j)) (hdY j)
  have hdx' : ∀ i', (ρ : WithTop ℝ) < v (x1 i' - x0 i') := fun i' => by
    have := logLiftO_val_lt_of_mem_mul v hm (hFF 1) (hdx i')
    simpa using this
  have hYs : ∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) < v (Y0 j) := by
    intro j
    have h1 : (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) < v (Y1 j) :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 (mul_lt_mul_of_pos_left hρlt (hwR j))) (hvY1 j)
    have h2 : Y0 j = Y1 j - (Y1 j - Y0 j) := by ring
    rw [h2]
    exact lt_of_lt_of_le (lt_min h1 (hdY' j)) (AddValuation.map_sub v _ _)
  let C' : Finset ℝ := insert t CY
  have hC'ne : C'.Nonempty := ⟨t, Finset.mem_insert_self _ _⟩
  set ρ' := C'.min' hC'ne with hρ'def
  have hρρ' : ρ < ρ' := by
    rw [hρ'def, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; exact hρlt
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      have hjt := (Finset.mem_filter.1 hj).2
      have := hYs j
      rw [← huntop _ hjt, WithTop.coe_lt_coe] at this
      rw [lt_div_iff₀ (hwR j)]
      linarith
  have hρ't : ρ' ≤ t := C'.min'_le t (Finset.mem_insert_self _ _)
  have hρ'Y : ∀ j, (((w j : ℝ) * ρ' : ℝ) : WithTop ℝ) ≤ v (Y0 j) := by
    intro j
    by_cases hj : v (Y0 j) = ⊤
    · rw [hj]; exact le_top
    · rw [← huntop _ hj, WithTop.coe_le_coe]
      have := C'.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩))
      rw [← hρ'def, le_div_iff₀ (hwR j)] at this
      linarith
  have hx0s : ∀ i', (ρ : WithTop ℝ) < v (x0 i') := fun i' =>
    lt_of_lt_of_le (WithTop.coe_lt_coe.2 hρρ') (hx0val ρ' (hρ0.trans hρρ'.le) hρ't hρ'Y i')
  have hx1s : ∀ i', (ρ : WithTop ℝ) < v (x1 i') := by
    intro i'
    have h2 : x1 i' = x0 i' + (x1 i' - x0 i') := by ring
    rw [h2]
    exact lt_of_lt_of_le (lt_min (hx0s i') (hdx' i')) (RealValuation.min_le_apply_add v _ _)
  have hmem := C.min'_mem hCne
  rw [← hρdef] at hmem
  rcases Finset.mem_insert.1 hmem with h | h
  · exact absurd h hρlt.ne
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨i', hi', hi''⟩ := Finset.mem_image.1 h
    have := hx1s i'
    rw [← huntop _ (Finset.mem_filter.1 hi').2, hi''] at this
    exact lt_irrefl _ this
  · obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
    have := hYs j
    rw [← huntop _ (Finset.mem_filter.1 hj).2, WithTop.coe_lt_coe] at this
    have hw' := hwR j
    have e1 : (w j : ℝ) * (logLiftOReal (v (Y0 j)) / (w j : ℝ)) = logLiftOReal (v (Y0 j)) := by
      field_simp
    rw [← hj', e1] at this
    exact lt_irrefl _ this

end Perturb

section Filtration

variable {R : Type*} [CommRing R] [IsLocalRing R] {s m a : ℕ} {e : Fin s → R}

theorem logLiftO_monomial_mul {m a s : ℕ} (x : Fin m → R) (Y : Fin a → R) (e : Fin s → R)
    (α α' : Fin m → ℕ) (β β' : Fin a → ℕ) (γ γ' : Fin s → ℕ) :
    ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) *
        ((∏ i, x i ^ α' i) * (∏ j, Y j ^ β' j) * ∏ j, e j ^ γ' j) =
      (∏ i, x i ^ (α + α') i) * (∏ j, Y j ^ (β + β') j) * ∏ j, e j ^ (γ + γ') j := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem logLiftO_filtration_mul (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (r r' : ℝ) :
    logFiltration (e := e) x Y w ε r * logFiltration (e := e) x Y w ε r' ≤
      logFiltration (e := e) x Y w ε (r + r') := by
  rw [logFiltration, logFiltration, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨g, ⟨α, β, γ, hw, rfl⟩, g', ⟨α', β', γ', hw', rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨α + α', β + β', γ + γ', ?_, logLiftO_monomial_mul x Y e _ _ _ _ _ _⟩
  simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  linarith

theorem logLiftO_filtration_anti (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r :=
  Ideal.span_mono fun _ ⟨α, β, γ, hw, hg⟩ => ⟨α, β, γ, h.trans hw, hg⟩

theorem logLiftO_filtration_nonpos (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {r : ℝ} (h : r ≤ 0) : logFiltration (e := e) x Y w ε r = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, 0, 0, by simpa using h, by simp⟩

theorem logLiftO_single_prod {n : ℕ} (z : Fin n → R) (k : Fin n) :
    ∏ i, z i ^ (Pi.single k 1 : Fin n → ℕ) i = z k := by
  rw [Finset.prod_eq_single k (fun i _ hi => by rw [Pi.single_eq_of_ne hi, pow_zero])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, pow_one]

theorem logLiftO_single_sum {n : ℕ} (c : Fin n → ℝ) (k : Fin n) :
    ∑ i, ((Pi.single k 1 : Fin n → ℕ) i : ℝ) * c i = c k := by
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same]
  simp

theorem logLiftO_x_mem (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (i : Fin m) : x i ∈ logFiltration (e := e) x Y w ε 1 := by
  refine Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩
  · have := logLiftO_single_sum (fun _ => (1 : ℝ)) i
    simp only [mul_one] at this
    simp [this]
  · simp [logLiftO_single_prod]

theorem logLiftO_Y_mem (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (j : Fin a) : Y j ∈ logFiltration (e := e) x Y w ε (w j) := by
  refine Ideal.subset_span ⟨0, Pi.single j 1, 0, ?_, ?_⟩
  · have := logLiftO_single_sum (fun j => (w j : ℝ)) j
    simp [this]
  · simp [logLiftO_single_prod]

theorem logLiftO_e_mem (x : Fin m → R) (Y : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (k : Fin s) : e k ∈ logFiltration (e := e) x Y w ε (ε k) := by
  refine Ideal.subset_span ⟨0, 0, Pi.single k 1, ?_, ?_⟩
  · have := logLiftO_single_sum ε k
    simp [this]
  · simp [logLiftO_single_prod]

def LogLiftOClose (F : ℝ → Ideal R) (M : Ideal R) (c : ℝ) (y y' : R) : Prop :=
  y ∈ F c ∧ y' ∈ F c ∧ y - y' ∈ M * F c

theorem logLiftOClose_mul {F : ℝ → Ideal R} (hF : ∀ c d, F c * F d ≤ F (c + d)) {M : Ideal R}
    {c d : ℝ} {y y' z z' : R} (h₁ : LogLiftOClose F M c y y') (h₂ : LogLiftOClose F M d z z') :
    LogLiftOClose F M (c + d) (y * z) (y' * z') := by
  obtain ⟨hy, hy', hd₁⟩ := h₁
  obtain ⟨hz, hz', hd₂⟩ := h₂
  refine ⟨hF c d (Ideal.mul_mem_mul hy hz), hF c d (Ideal.mul_mem_mul hy' hz'), ?_⟩
  have e1 : y * z - y' * z' = y * (z - z') + (y - y') * z' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have h3 : y * (z - z') ∈ F c * (M * F d) := Ideal.mul_mem_mul hy hd₂
    rw [mul_left_comm] at h3
    exact Ideal.mul_mono_right (hF c d) h3
  · have h3 : (y - y') * z' ∈ (M * F c) * F d := Ideal.mul_mem_mul hd₁ hz'
    rw [mul_assoc] at h3
    exact Ideal.mul_mono_right (hF c d) h3

theorem logLiftOClose_prod {F : ℝ → Ideal R} (hF : ∀ c d, F c * F d ≤ F (c + d))
    (hF0 : F 0 = ⊤) {M : Ideal R} {n : ℕ} {c : Fin n → ℝ} {y y' : Fin n → R}
    (h : ∀ j, LogLiftOClose F M (c j) (y j) (y' j)) (b : Fin n → ℕ) :
    LogLiftOClose F M (∑ j, (b j : ℝ) * c j) (∏ j, y j ^ b j) (∏ j, y' j ^ b j) := by
  classical
  have hone : LogLiftOClose F M 0 1 1 :=
    ⟨hF0 ▸ Submodule.mem_top, hF0 ▸ Submodule.mem_top, by rw [sub_self]; exact Ideal.zero_mem _⟩
  have hpow : ∀ j (k : ℕ), LogLiftOClose F M (k * c j) (y j ^ k) (y' j ^ k) := by
    intro j k
    induction k with
    | zero => simpa using hone
    | succ k ih =>
      have := logLiftOClose_mul hF ih (h j)
      rw [pow_succ, pow_succ]
      convert this using 2
      push_cast
      ring
  have key : ∀ S : Finset (Fin n), LogLiftOClose F M (∑ j ∈ S, (b j : ℝ) * c j)
      (∏ j ∈ S, y j ^ b j) (∏ j ∈ S, y' j ^ b j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hone
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk, Finset.prod_insert hk]
      exact logLiftOClose_mul hF (hpow k (b k)) ih
  exact key Finset.univ

end Filtration

theorem logLiftO_filtration_le_centre {R : Type*} [CommRing R] [IsLocalRing R] {s m a : ℕ}
    (e : Fin s → R) (x0 : Fin m → R) (Y0 : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℚ)
    (hε : ∀ k, 0 ≤ ε k) {r : ℝ} (hr : 0 < r) :
    logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) r ≤
      Ideal.span (Set.range x0 ∪ Set.range Y0 ∪ {z | ∃ k, 0 < ε k ∧ z = e k}) := by
  classical
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hwt, rfl⟩
  by_cases hα : ∃ i, α i ≠ 0
  · obtain ⟨i, hi⟩ := hα
    rw [mul_assoc]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
  push_neg at hα
  by_cases hβ : ∃ j, β j ≠ 0
  · obtain ⟨j, hj⟩ := hβ
    rw [mul_comm (∏ i, x0 i ^ α i), mul_assoc]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
  push_neg at hβ
  have hpos : 0 < ∑ k, (γ k : ℝ) * (ε k : ℝ) := by
    have := lt_of_lt_of_le hr hwt
    simpa [hα, hβ] using this
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := fun k => (γ k : ℝ) * (ε k : ℝ)) (by simpa using hpos)
  have hγk : γ k ≠ 0 := by
    intro h; rw [h] at hk; simp at hk
  have hεk : 0 < ε k := by
    by_contra h
    push_neg at h
    have : (γ k : ℝ) * (ε k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h)
    linarith
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  refine Ideal.mul_mem_right _ _ ?_
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hγk
  rw [hn, pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨k, hεk, rfl⟩))

section Compare

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem logLiftO_filtration_eq {s m a : ℕ} (e : Fin s → R) (x0 x1 : Fin m → R)
    (Y0 Y1 : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℚ)
    (hdx : ∀ i, x1 i - x0 i ∈ maximalIdeal R *
      logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) 1)
    (hdY : ∀ j, Y1 j - Y0 j ∈ maximalIdeal R *
      logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) (w j))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) r =
      Ideal.span (Set.range x1) ⊔ logMonomialIdeal Y1 w e ε r := by
  classical
  set F : ℝ → Ideal R := logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) with hFdef
  have hF : ∀ c d, F c * F d ≤ F (c + d) := logLiftO_filtration_mul x0 Y0 w _
  have hF0 : F 0 = ⊤ := logLiftO_filtration_nonpos x0 Y0 w _ le_rfl
  have hcx : ∀ i, LogLiftOClose F (maximalIdeal R) 1 (x1 i) (x0 i) := fun i =>
    ⟨by
      have : x1 i = x0 i + (x1 i - x0 i) := by ring
      rw [this]
      exact Ideal.add_mem _ (logLiftO_x_mem x0 Y0 w _ i) (Ideal.mul_le_right (hdx i)),
     logLiftO_x_mem x0 Y0 w _ i, hdx i⟩
  have hcY : ∀ j, LogLiftOClose F (maximalIdeal R) (w j) (Y1 j) (Y0 j) := fun j =>
    ⟨by
      have : Y1 j = Y0 j + (Y1 j - Y0 j) := by ring
      rw [this]
      exact Ideal.add_mem _ (logLiftO_Y_mem x0 Y0 w _ j) (Ideal.mul_le_right (hdY j)),
     logLiftO_Y_mem x0 Y0 w _ j, hdY j⟩
  have hce : ∀ k, LogLiftOClose F (maximalIdeal R) (ε k) (e k) (e k) := fun k =>
    ⟨logLiftO_e_mem x0 Y0 w _ k, logLiftO_e_mem x0 Y0 w _ k,
      by rw [sub_self]; exact Ideal.zero_mem _⟩
  have hmono : ∀ (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ),
      LogLiftOClose F (maximalIdeal R)
        (∑ i, (α i : ℝ) * 1 + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ k, (γ k : ℝ) * (ε k : ℝ))
        ((∏ i, x1 i ^ α i) * (∏ j, Y1 j ^ β j) * ∏ k, e k ^ γ k)
        ((∏ i, x0 i ^ α i) * (∏ j, Y0 j ^ β j) * ∏ k, e k ^ γ k) := fun α β γ =>
    logLiftOClose_mul hF (logLiftOClose_mul hF (logLiftOClose_prod hF hF0 hcx α)
      (logLiftOClose_prod hF hF0 hcY β)) (logLiftOClose_prod hF hF0 hce γ)
  set G := Ideal.span (Set.range x1) ⊔ logMonomialIdeal Y1 w e ε r with hGdef

  have hnewG : ∀ (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ),
      r ≤ ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ k, (γ k : ℝ) * (ε k : ℝ) →
      (∏ i, x1 i ^ α i) * (∏ j, Y1 j ^ β j) * ∏ k, e k ^ γ k ∈ G := by
    intro α β γ hw
    by_cases hα : ∃ i, α i ≠ 0
    · obtain ⟨i, hi⟩ := hα
      refine Ideal.mem_sup_left ?_
      rw [mul_assoc]
      refine Ideal.mul_mem_right _ _ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine Ideal.mul_mem_right _ _ ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hk, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · push_neg at hα
      refine Ideal.mem_sup_right (Ideal.subset_span ⟨β, γ, ?_, ?_⟩)
      · simpa [hα] using hw
      · simp [hα]
  have hle1 : F r ≤ G := by
    refine logLiftO_nakayama ?_
    rw [hFdef, logFiltration, Ideal.span_le]
    rintro _ ⟨α, β, γ, hw, rfl⟩
    obtain ⟨hnew, -, hdiff⟩ := hmono α β γ
    have hw' : r ≤ ∑ i, (α i : ℝ) * 1 + ∑ j, (β j : ℝ) * (w j : ℝ) +
        ∑ k, (γ k : ℝ) * (ε k : ℝ) := by simpa using hw
    have h1 := hnewG α β γ hw
    have h2 : _ ∈ maximalIdeal R * F r :=
      Ideal.mul_mono_right (logLiftO_filtration_anti x0 Y0 w _ hw') hdiff
    set y1 := (∏ i, x1 i ^ α i) * (∏ j, Y1 j ^ β j) * ∏ k, e k ^ γ k
    set y0 := (∏ i, x0 i ^ α i) * (∏ j, Y0 j ^ β j) * ∏ k, e k ^ γ k
    have : y0 = y1 - (y1 - y0) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
  refine le_antisymm hle1 (sup_le ?_ ?_)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact logLiftO_filtration_anti x0 Y0 w _ hr1 (hcx i).1
  · rw [logMonomialIdeal, Ideal.span_le]
    rintro _ ⟨b, c, hw, rfl⟩
    obtain ⟨hnew, -, -⟩ := hmono 0 b c
    have hw' : r ≤ ∑ i, ((0 : Fin m → ℕ) i : ℝ) * 1 + ∑ j, (b j : ℝ) * (w j : ℝ) +
        ∑ k, (c k : ℝ) * (ε k : ℝ) := by simpa using hw
    have := logLiftO_filtration_anti x0 Y0 w _ hw' hnew
    simpa using this

theorem logLiftO_centre_eq {s m a : ℕ} (e : Fin s → R) (x0 x1 : Fin m → R)
    (Y0 Y1 : Fin a → R) (w : Fin a → ℚ) (ε : Fin s → ℚ) (hw : ∀ j, 0 < w j)
    (hε : ∀ k, 0 ≤ ε k)
    (hdx : ∀ i, x1 i - x0 i ∈ maximalIdeal R *
      logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) 1)
    (hdY : ∀ j, Y1 j - Y0 j ∈ maximalIdeal R *
      logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ)) (w j)) :
    Ideal.span (Set.range x0 ∪ Set.range Y0 ∪ {z | ∃ k, 0 < ε k ∧ z = e k}) =
      Ideal.span (Set.range x1 ∪ Set.range Y1 ∪ {z | ∃ k, 0 < ε k ∧ z = e k}) := by
  classical
  set P0 := Ideal.span (Set.range x0 ∪ Set.range Y0 ∪ {z | ∃ k, 0 < ε k ∧ z = e k})
  set P1 := Ideal.span (Set.range x1 ∪ Set.range Y1 ∪ {z | ∃ k, 0 < ε k ∧ z = e k})
  set F : ℝ → Ideal R := logFiltration (e := e) x0 Y0 w (fun k => (ε k : ℝ))
  have hFP : ∀ r : ℝ, 0 < r → F r ≤ P0 := fun r hr =>
    logLiftO_filtration_le_centre e x0 Y0 w ε hε hr
  have hwR : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast hw j
  have hP1 : P1 ≤ P0 := by
    rw [Ideal.span_le]
    rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | h)
    · have : x1 i = x0 i + (x1 i - x0 i) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
        (hFP 1 one_pos (Ideal.mul_le_right (hdx i)))
    · have : Y1 j = Y0 j + (Y1 j - Y0 j) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
        (hFP _ (hwR j) (Ideal.mul_le_right (hdY j)))
    · exact Ideal.subset_span (Or.inr h)
  refine le_antisymm (logLiftO_nakayama ?_) hP1
  rw [Ideal.span_le]
  rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | h)
  · have : x0 i = x1 i - (x1 i - x0 i) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))))
      (Ideal.mem_sup_right (Ideal.mul_mono_right (hFP 1 one_pos) (hdx i)))
  · have : Y0 j = Y1 j - (Y1 j - Y0 j) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))))
      (Ideal.mem_sup_right (Ideal.mul_mono_right (hFP _ (hwR j)) (hdY j)))
  · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr h))

end Compare

section Helpers

theorem logLiftO_approx {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] (ι : A →+* B)
    (hsurj : ∀ r : B, ∃ s : A, ι s - r ∈ maximalIdeal B) (I : Ideal A) {d : B}
    (hd : d ∈ I.map ι) : ∃ o ∈ I, ι o - d ∈ maximalIdeal B * I.map ι := by
  have hd' : d ∈ Submodule.span B (ι '' I) := hd
  clear hd
  induction hd' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨o, ho, rfl⟩ := hy
    exact ⟨o, ho, by rw [sub_self]; exact Ideal.zero_mem _⟩
  | zero => exact ⟨0, I.zero_mem, by rw [map_zero, sub_self]; exact Ideal.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨o, ho, h⟩ := hy
    obtain ⟨o', ho', h'⟩ := hz
    refine ⟨o + o', I.add_mem ho ho', ?_⟩
    have : ι (o + o') - (y + z) = (ι o - y) + (ι o' - z) := by rw [map_add]; ring
    rw [this]
    exact Ideal.add_mem _ h h'
  | smul c y hy ih =>
    obtain ⟨o, ho, h⟩ := ih
    obtain ⟨t, ht⟩ := hsurj c
    refine ⟨t * o, I.mul_mem_left t ho, ?_⟩
    have : ι (t * o) - c • y = (ι t - c) * ι o + c * (ι o - y) := by
      rw [map_mul, smul_eq_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ht (Ideal.mem_map_of_mem ι ho))
      (Ideal.mul_mem_left _ _ h)

theorem logLiftO_range_append {α : Type*} {a f : ℕ} (Y : Fin a → α) (u : Fin f → α) :
    Set.range (Fin.append Y u) = Set.range Y ∪ Set.range u := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left Y u j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right Y u j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd f j, Fin.append_left Y u j⟩
    · exact ⟨Fin.natAdd a j, Fin.append_right Y u j⟩

theorem logLiftO_span_four {R : Type*} [CommRing R] (A B C E : Set R) :
    Ideal.span (A ∪ B ∪ C ∪ E) = Ideal.span (A ∪ (B ∪ C)) ⊔ Ideal.span E := by
  rw [Ideal.span_union, Set.union_assoc A B C]

theorem logLiftO_map_monomialIdeal {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {a : ℕ} {ι : Type} [Fintype ι] (Y : Fin a → A) (w : Fin a → ℚ) (e : ι → A) (ε : ι → ℚ)
    (r : ℝ) :
    (logMonomialIdeal Y w e ε r).map φ = logMonomialIdeal (fun j => φ (Y j)) w (fun j => φ (e j)) ε r := by
  rw [logMonomialIdeal, logMonomialIdeal, Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨b, c, hw, rfl⟩, rfl⟩
    exact ⟨b, c, hw, by simp [map_prod, map_pow]⟩
  · rintro ⟨b, c, hw, rfl⟩
    exact ⟨_, ⟨b, c, hw, rfl⟩, by simp [map_prod, map_pow]⟩

theorem logLiftO_monomialIdeal_reindex {A : Type*} [CommRing A] {a : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (σ : ι ≃ κ) (Y : Fin a → A) (w : Fin a → ℚ) (e : κ → A)
    (ε : κ → ℚ) (r : ℝ) :
    logMonomialIdeal Y w (fun j => e (σ j)) (fun j => ε (σ j)) r = logMonomialIdeal Y w e ε r := by
  rw [logMonomialIdeal, logMonomialIdeal]
  congr 1
  ext z
  constructor
  · rintro ⟨b, c, hw, rfl⟩
    refine ⟨b, fun k => c (σ.symm k), ?_, ?_⟩
    · have h1 : ∑ j, (c j : ℝ) * (ε (σ j) : ℝ) = ∑ k, ((c (σ.symm k) : ℕ) : ℝ) * (ε k : ℝ) :=
        Fintype.sum_equiv σ _ _ (fun j => by simp)
      rw [← h1]
      exact hw
    · congr 1
      exact Fintype.prod_equiv σ _ _ (fun j => by simp)
  · rintro ⟨b, c, hw, rfl⟩
    refine ⟨b, fun j => c (σ j), ?_, ?_⟩
    · have h1 : ∑ j, ((c (σ j) : ℕ) : ℝ) * (ε (σ j) : ℝ) = ∑ k, (c k : ℝ) * (ε k : ℝ) :=
        Fintype.sum_equiv σ _ _ (fun j => rfl)
      rw [h1]
      exact hw
    · congr 1
      exact (Fintype.prod_equiv σ (fun j => e (σ j) ^ c (σ j)) (fun k => e k ^ c k)
        (fun j => rfl)).symm

end Helpers

section Stratum

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logLiftO_stratum_independent {Ng : ℕ} (g : Gauge Ng) (hD : IsLogGerm D e p₀ N₀)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) (c : Fin (a + f) → D)
    (hc : ∑ j, c j * Fin.append Y u j ∈ maximalIdeal D ^ 2 ⊔ Ideal.span (Set.range e)) :
    ∀ j, c j ∈ maximalIdeal D := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  obtain ⟨hspan, hdim, M, hred⟩ := IsLogGermLift.isLogPreLift g hD hL
  set I := Ideal.span (Set.range e) with hIdef
  have hIm : I ≤ maximalIdeal D :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hD.mem_maximalIdeal j)
  have hradm : I.radical ≤ maximalIdeal D :=
    (maximalIdeal.isMaximal D).isPrime.radical_le_iff.2 hIm
  have : Nontrivial (logStratum D e) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hradm)
  set π := logStratumMk D e with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsLocalHom π := IsLocalHom.of_surjective π hπs
  have hmS : (maximalIdeal D).map π = maximalIdeal (logStratum D e) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ hπs
  have hdimS : ringKrullDim (logStratum D e) = ((a + f : ℕ) : WithBot ℕ∞) := by
    have h1 : ringKrullDim (logStratum D e) = ringKrullDim (D ⧸ I) := by
      show ringKrullDim (D ⧸ I.radical) = _
      rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
    rw [h1]
    have h2 := hD.dim_quotient
    rw [hdim] at h2
    generalize ringKrullDim (D ⧸ I) = X at h2 ⊢
    induction X using WithBot.recBotCoe with
    | bot =>
      rw [WithBot.bot_add] at h2
      exact absurd h2.symm (WithBot.natCast_ne_bot _)
    | coe X =>
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_natCast, WithBot.coe_inj] at h2
      induction X using ENat.recTopCoe with
      | top =>
        rw [top_add] at h2
        exact absurd h2 (ENat.top_ne_coe _)
      | coe X =>
        have h4 : X + s = a + f + s := by exact_mod_cast h2
        have h5 : X = a + f := by omega
        rw [h5]
        norm_cast
  set t : Fin (a + f) → logStratum D e := fun k => π (Fin.append Y u k) with ht
  have hYm : ∀ j, Y j ∈ maximalIdeal D := fun j => hspan ▸
    Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hum : ∀ k, u k ∈ maximalIdeal D := fun k => hspan ▸
    Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
  have htm : ∀ k, t k ∈ maximalIdeal (logStratum D e) := by
    intro k
    rw [← hmS]
    refine Ideal.mem_map_of_mem _ ?_
    induction k using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hYm j
    | right j => rw [Fin.append_right]; exact hum j
  have hrange : Set.range t = Set.range (fun j => π (Y j)) ∪ Set.range (fun k => π (u k)) := by
    rw [ht, show (fun k => π (Fin.append Y u k)) = π ∘ Fin.append Y u from rfl, Set.range_comp,
      logLiftO_range_append, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hred' : ∃ M : ℕ, maximalIdeal (logStratum D e) ^ (M + 1) =
      Ideal.span (Set.range t) * maximalIdeal (logStratum D e) ^ M :=
    ⟨M, by rw [← hmS, hred, hrange]⟩
  have hsum : ∑ j, π (c j) * t j ∈ maximalIdeal (logStratum D e) ^ 2 := by
    have h1 : ∑ j, π (c j) * t j = π (∑ j, c j * Fin.append Y u j) := by
      rw [map_sum]
      simp only [map_mul, ht]
    rw [h1]
    have h2 := Ideal.mem_map_of_mem π hc
    rw [Ideal.map_sup, Ideal.map_pow, hmS] at h2
    have h3 : I.map π = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, hπ, logStratumMk, Ideal.mk_ker]
      exact Ideal.le_radical
    rwa [h3, sup_bot_eq] at h2
  intro j
  have key := logLiftO_reduction_independent hdimS t htm hred' (fun k => π (c k)) hsum j
  have : c j ∈ (maximalIdeal (logStratum D e)).comap π := key
  rwa [IsLocalRing.maximalIdeal_comap] at this

end Stratum

section Main

theorem logLiftO_nat_of_rat (q : ℚ) (hq : 0 ≤ q) {N : ℕ} (h : q.den ∣ N) :
    ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (q : ℝ) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  have h2 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have h3 : ((t * q.num.toNat : ℕ) : ℚ) = ((q.den * t : ℕ) : ℚ) * q := by
    push_cast
    rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1, h2]
    ring
  exact_mod_cast h3

theorem logLiftO_exists {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p) :
    ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
      ∃ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ),
        IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u w ∧
          IsIndependentModulo e x Y u := by
  intro O _ _ ι _ e hO hmu hw0
  classical
  have : IsNoetherianRing O := hO.excellent.1
  have : IsDomain O := hO.isDomain
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  obtain ⟨hD, hchar⟩ := logLocal_completion_isLogGerm hO
  have hgood : gau.Good (ringChar (ResidueField (logCompletion O))) :=
    hg _ (hchar ▸ hO.le_residueChar)
  obtain ⟨m, a, f, xs, Ys, us, w, hL, hopt⟩ := logOptimal_exists gau hgood hD
  obtain ⟨hεΩ, -, -⟩ := logEpStar_spec gau hgood hD
  set eD := logOFamily O e with heD
  set εs := logEpStar (logCompletion O) eD gau gau with hεs
  have hεL : (fun k => (εs k : ℝ)) ∈ logOmega (e := eD) xs Ys w := by
    obtain ⟨m', a', f', x', Y', u', w', hL', hε'⟩ := hεΩ
    exact hopt m' a' f' x' Y' u' w' hL' hε'
  have hDm : ∀ k, eD k ∈ maximalIdeal (logCompletion O) := hD.mem_maximalIdeal
  set E : Ideal (logCompletion O) := Ideal.span (Set.range eD) with hE
  have hEm : E ≤ maximalIdeal (logCompletion O) :=
    Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hDm k)
  obtain ⟨hspanL, hdimL, hwL, hpsiL, hlevL⟩ := id hL
  have hxsm : ∀ i, xs i ∈ maximalIdeal (logCompletion O) := fun i =>
    hspanL ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hYsm : ∀ j, Ys j ∈ maximalIdeal (logCompletion O) := fun j =>
    hspanL ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have husm : ∀ k, us k ∈ maximalIdeal (logCompletion O) := fun k =>
    hspanL ▸ Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
  have hspanL' : Ideal.span (Set.range xs ∪ Set.range (Fin.append Ys us)) ⊔ E =
      maximalIdeal (logCompletion O) := by
    rw [logLiftO_range_append, ← logLiftO_span_four, hspanL]
  obtain ⟨m', σ, hσ, hspan', hind'⟩ := logLiftO_exists_subfamily xs (Fin.append Ys us) E hEm
    hxsm hspanL' (logLiftO_stratum_independent gau hD hL)
  set xs' : Fin m' → logCompletion O := fun i => xs (σ i) with hxs'
  have hL' : IsLogGermLift (e := eD) gau xs' Ys us w := by
    refine ⟨?_, hdimL, hwL, hpsiL, fun i => hlevL (σ i)⟩
    rw [logLiftO_span_four, ← logLiftO_range_append]
    exact hspan'
  have hεL' : (fun k => (εs k : ℝ)) ∈ logOmega (e := eD) xs' Ys w :=
    ⟨hεL.1, fun i => hεL.2 (σ i)⟩
  obtain ⟨hdI, hPs⟩ := logDIdeal_eq gau hgood hD hL' hεL'
  obtain ⟨hmapI, hmapP⟩ := logO_map_ideals gau hg e hO hmu hw0
  set ιO := algebraMap O (logCompletion O) with hιO
  have hcpl := LocalInvariant.isLocalCompletion_adicCompletion O
  have hsurjn : ∀ (n : ℕ) (r : logCompletion O), ∃ t : O,
      ιO t - r ∈ maximalIdeal (logCompletion O) ^ n := by
    intro n r
    obtain ⟨t, ht⟩ := hcpl.surjective_mod_pow n (Ideal.Quotient.mk _ r)
    exact ⟨t, Ideal.Quotient.eq.1 ht⟩
  have hsurj : ∀ r : logCompletion O, ∃ t : O, ιO t - r ∈ maximalIdeal (logCompletion O) :=
    fun r => by simpa using hsurjn 1 r
  set F := logFiltration (e := eD) xs' Ys w (fun k => (εs k : ℝ)) with hF
  have hdF : ∀ r : ℝ, 0 < r → r ≤ 1 → (logOIdeal gau O e r).map ιO = F r := fun r hr hr1 =>
    (hmapI r hr hr1).trans (hdI r hr hr1)
  have hwR : ∀ j, (0 : ℝ) < w j ∧ (w j : ℝ) ≤ 1 := fun j =>
    ⟨by exact_mod_cast (hwL j).1, by exact_mod_cast (hwL j).2⟩
  have hxa : ∀ i, ∃ o ∈ logOIdeal gau O e 1, ιO o - xs' i ∈ maximalIdeal (logCompletion O) * F 1 := by
    intro i
    have hmem : xs' i ∈ (logOIdeal gau O e 1).map ιO :=
      (hdF 1 one_pos le_rfl) ▸ logLiftO_x_mem xs' Ys w _ i
    obtain ⟨o, ho, h⟩ := logLiftO_approx ιO hsurj _ hmem
    exact ⟨o, ho, (hdF 1 one_pos le_rfl) ▸ h⟩
  choose xo hxo hdxo using hxa
  have hYa : ∀ j, ∃ o ∈ logOIdeal gau O e (w j),
      ιO o - Ys j ∈ maximalIdeal (logCompletion O) * F (w j) := by
    intro j
    have hmem : Ys j ∈ (logOIdeal gau O e (w j)).map ιO :=
      (hdF _ (hwR j).1 (hwR j).2) ▸ logLiftO_Y_mem xs' Ys w _ j
    obtain ⟨o, ho, h⟩ := logLiftO_approx ιO hsurj _ hmem
    exact ⟨o, ho, (hdF _ (hwR j).1 (hwR j).2) ▸ h⟩
  choose Yo hYo hdYo using hYa
  choose uo hduo using fun k => hsurjn 2 (us k)
  have : IsReduced (logCompletion O) := hD.isReduced
  have hεnn : ∀ k, 0 ≤ εs k := fun k => by
    have := hεL.1 k
    simp only at this
    exact_mod_cast this
  have hP0m : Ideal.span (Set.range xs' ∪ Set.range Ys ∪ {z | ∃ k, 0 < εs k ∧ z = eD k}) ≤
      maximalIdeal (logCompletion O) :=
    Ideal.span_le.2 (by
      rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, -, rfl⟩)
      exacts [hxsm _, hYsm j, hDm k])
  have hFm : ∀ r : ℝ, 0 < r → F r ≤ maximalIdeal (logCompletion O) := fun r hr =>
    (logLiftO_filtration_le_centre eD xs' Ys w εs hεnn hr).trans hP0m
  have hxom : ∀ i, ιO (xo i) ∈ maximalIdeal (logCompletion O) := by
    intro i
    have : ιO (xo i) = xs' i + (ιO (xo i) - xs' i) := by ring
    rw [this]
    exact add_mem (hxsm _) (Ideal.mul_le_left (hdxo i))
  have hYom : ∀ j, ιO (Yo j) ∈ maximalIdeal (logCompletion O) := by
    intro j
    have : ιO (Yo j) = Ys j + (ιO (Yo j) - Ys j) := by ring
    rw [this]
    exact add_mem (hYsm j) (Ideal.mul_le_left (hdYo j))
  have huom : ∀ k, ιO (uo k) ∈ maximalIdeal (logCompletion O) := by
    intro k
    have : ιO (uo k) = us k + (ιO (uo k) - us k) := by ring
    rw [this]
    exact add_mem (husm k) (Ideal.pow_le_self two_ne_zero (hduo k))
  have hlev : ∀ i, ιO (xo i) ∈ valuativeLevel (Fin.append (fun j => ιO (Yo j)) eD)
      (Fin.append (fun j => (w j : ℝ)) (fun k => (εs k : ℝ))) 1 :=
    logLiftO_level_perturb eD xs' (fun i => ιO (xo i)) Ys (fun j => ιO (Yo j)) w
      (fun k => (εs k : ℝ)) (fun j => (hwL j).1) (fun k => hεL.1 k) hDm hYom hεL'.2 hdxo hdYo
  have hFeq : ∀ r : ℝ, 0 < r → r ≤ 1 → F r = Ideal.span (Set.range (fun i => ιO (xo i))) ⊔
      logMonomialIdeal (fun j => ιO (Yo j)) w eD εs r := fun r hr hr1 =>
    logLiftO_filtration_eq eD xs' (fun i => ιO (xo i)) Ys (fun j => ιO (Yo j)) w εs hdxo hdYo hr hr1
  have hPeq := logLiftO_centre_eq eD xs' (fun i => ιO (xo i)) Ys (fun j => ιO (Yo j)) w εs
    (fun j => (hwL j).1) hεnn hdxo hdYo
  set σι := Fintype.equivFin ι with hσι
  have heDσ : (fun j => eD (σι j)) = fun j => ιO (e j) := by
    funext j
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j))) = _
    rw [Equiv.symm_apply_apply]
  have hεO : (fun j => εs (σι j)) = logOWeights gau O e := by
    funext j
    rw [logOWeights_eq_logEpStar]
  have hlmi : ∀ r, (logMonomialIdeal Yo w e (logOWeights gau O e) r).map ιO =
      logMonomialIdeal (fun j => ιO (Yo j)) w eD εs r := by
    intro r
    rw [logLiftO_map_monomialIdeal, ← heDσ, ← hεO, logLiftO_monomialIdeal_reindex]
  have : IsLocalHom ιO := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hcpl
  have hcm : ∀ I : Ideal O, (I.map ιO).comap ιO = I := fun I =>
    flatLocal_comap_map_eq (A := O) (B := logCompletion O) I
  have hideal : ∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau O e r =
      Ideal.span (Set.range xo) ⊔ logMonomialIdeal Yo w e (logOWeights gau O e) r := by
    intro r hr hr1
    rw [logOIdeal_eq_comap, hdI r hr hr1, hFeq r hr hr1]
    have h1 : Ideal.span (Set.range (fun i => ιO (xo i))) ⊔
        logMonomialIdeal (fun j => ιO (Yo j)) w eD εs r =
        (Ideal.span (Set.range xo) ⊔ logMonomialIdeal Yo w e (logOWeights gau O e) r).map ιO := by
      rw [Ideal.map_sup, Ideal.map_span, hlmi, ← Set.range_comp]
      rfl
    rw [h1, hcm]
  have hcentre : logOCentre gau O e = Ideal.span (Set.range xo ∪ Set.range Yo ∪
      {g | ∃ j, 0 < logOWeights gau O e j ∧ g = e j}) := by
    rw [logOCentre_eq_comap, hPs, hPeq]
    have h1 : Set.range (fun i => ιO (xo i)) ∪ Set.range (fun j => ιO (Yo j)) ∪
        {z | ∃ k, 0 < εs k ∧ z = eD k} =
        ιO '' (Set.range xo ∪ Set.range Yo ∪ {g | ∃ j, 0 < logOWeights gau O e j ∧ g = e j}) := by
      rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp]
      congr 1
      ext z
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨e (σι.symm k), ⟨σι.symm k, ?_, rfl⟩, rfl⟩
        rw [← hεO]
        simpa using hk
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨σι j, ?_, (congrFun heDσ j).symm⟩
        rw [← hεO] at hj
        exact hj
    rw [h1, ← Ideal.map_span, hcm]
  have hmO : (maximalIdeal O).map ιO = maximalIdeal (logCompletion O) :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hcpl
  have hm2 : ∀ r : ℝ, 0 < r → maximalIdeal (logCompletion O) * F r ≤
      maximalIdeal (logCompletion O) ^ 2 := fun r hr => by
    rw [pow_two]
    exact Ideal.mul_mono_right (hFm r hr)
  have hspanO : Ideal.span (Set.range xo ∪ Set.range Yo ∪ Set.range uo ∪ Set.range e) =
      maximalIdeal O := by
    set S := Ideal.span (Set.range xo ∪ Set.range Yo ∪ Set.range uo ∪ Set.range e) with hSdef
    have hSmap : S.map ιO = maximalIdeal (logCompletion O) := by
      rw [hSdef, Ideal.map_span, Set.image_union, Set.image_union, Set.image_union,
        ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
      refine logLiftO_eq_maximalIdeal ?_ ?_
      · rw [Ideal.span_le]
        rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
        · exact hxom i
        · exact hYom j
        · exact huom k
        · exact hmO ▸ Ideal.mem_map_of_mem ιO (hO.mem_maximalIdeal j)
      · refine le_of_eq_of_le hL'.1.symm (Ideal.span_le.2 ?_)
        rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
        · have : xs' i = ιO (xo i) - (ιO (xo i) - xs' i) := by ring
          rw [this]
          exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
            (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))) (Ideal.mem_sup_right (hm2 1 one_pos (hdxo i)))
        · have : Ys j = ιO (Yo j) - (ιO (Yo j) - Ys j) := by ring
          rw [this]
          exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
            (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))) (Ideal.mem_sup_right (hm2 _ (hwR j).1 (hdYo j)))
        · have : us k = ιO (uo k) - (ιO (uo k) - us k) := by ring
          rw [this]
          exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
            (Or.inl (Or.inr ⟨k, rfl⟩)))) (Ideal.mem_sup_right (hduo k))
        · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨σι.symm k, rfl⟩))
    rw [← hcm S, hSmap, IsLocalRing.maximalIdeal_comap]
  have hdimO : ringKrullDim O = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
    rw [← Excellent.completionFacts_ringKrullDim O]
    exact hdimL
  have hεOj : ∀ j, logOWeights gau O e j = εs (σι j) := fun j => (congrFun hεO j).symm
  have hheq : ∀ i, ∃ (n : ℕ) (c : ℕ → O), 1 ≤ n ∧
      (∀ l : ℕ, c l ∈ logMonomialIdeal Yo w e (logOWeights gau O e) (l : ℝ)) ∧
      xo i ^ n + ∑ l ∈ Finset.Icc 1 n, c l * xo i ^ (n - l) = 0 := by
    set Nn : ℕ := (∏ j, (w j).den) * ∏ k, (εs k).den with hNn
    have hNpos : 0 < Nn := Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
      (Finset.prod_pos fun k _ => (εs k).den_pos)
    have hNposR : (0 : ℝ) < Nn := by exact_mod_cast hNpos
    choose nY hnY using fun j => logLiftO_nat_of_rat (w j) (hwL j).1.le
      (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j)) _)
    choose nE hnE using fun k => logLiftO_nat_of_rat (εs k) (hεnn k)
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun k => (εs k).den) (Finset.mem_univ k)) _)
    set nv : Fin (a + Fintype.card ι) → ℕ := Fin.append nY nE with hnv
    set ω : Fin (a + Fintype.card ι) → ℝ :=
      Fin.append (fun j => (w j : ℝ)) (fun k => (εs k : ℝ)) with hω
    have hnvω : (fun k => (nv k : ℝ)) = (Nn : ℝ) • ω := by
      funext k
      induction k using Fin.addCases with
      | left j =>
        simp only [nv, ω, Fin.append_left, Pi.smul_apply, smul_eq_mul]
        exact hnY j
      | right k =>
        simp only [nv, ω, Fin.append_right, Pi.smul_apply, smul_eq_mul]
        exact hnE k
    set zO : Fin (a + Fintype.card ι) → O := Fin.append Yo (fun k => e (σι.symm k)) with hzO
    have hzD : Fin.append (fun j => ιO (Yo j)) eD = fun k => ιO (zO k) := by
      funext k
      induction k using Fin.addCases with
      | left j => simp [zO]
      | right k => simp only [zO, Fin.append_right]; rfl
    have : Module.FaithfullyFlat O (logCompletion O) := Module.FaithfullyFlat.of_flat_of_isLocalHom
    intro i
    have h1 : ιO (xo i) ∈ valuativeLevel (fun k => ιO (zO k)) (fun k => (nv k : ℝ)) (Nn : ℝ) := by
      rw [hnvω, valuativeLevel_smul_weights _ _ _ hNposR, div_self hNposR.ne', ← hzD]
      exact hlev i
    have h2 : xo i ∈ valuativeLevel zO (fun k => (nv k : ℝ)) (Nn : ℝ) := by
      rw [← valuativeLevel_comap_of_faithfullyFlat (D' := logCompletion O) zO nv Nn]
      exact h1
    obtain ⟨n, c, hn, hc, heq⟩ := (valuativeLevel_iff_equation zO nv Nn (xo i)).1 h2
    refine ⟨n, c, hn, fun l => ?_, heq⟩
    refine (Ideal.span_le.2 ?_) (hc l)
    rintro _ ⟨β, hβ, rfl⟩
    have hprod : ∏ k, zO k ^ β k = (∏ j, Yo j ^ β (Fin.castAdd _ j)) *
        ∏ j, e j ^ β (Fin.natAdd a (σι j)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · simp [zO]
      · simp only [zO, Fin.append_right]
        exact (Fintype.prod_equiv σι (fun j => e j ^ β (Fin.natAdd a (σι j)))
          (fun k => e (σι.symm k) ^ β (Fin.natAdd a k)) (fun j => by simp)).symm
    refine Ideal.subset_span ⟨fun j => β (Fin.castAdd _ j), fun j => β (Fin.natAdd a (σι j)), ?_,
      hprod⟩
    have hβR : ((l * Nn : ℕ) : ℝ) ≤ ∑ k, (nv k : ℝ) * (β k : ℝ) := by exact_mod_cast hβ
    rw [Fin.sum_univ_add] at hβR
    simp only [nv, Fin.append_left, Fin.append_right] at hβR
    have e1 : ∑ j, (nY j : ℝ) * (β (Fin.castAdd _ j) : ℝ) =
        Nn * ∑ j, (β (Fin.castAdd _ j) : ℝ) * (w j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hnY j]
      ring
    have e2 : ∑ k, (nE k : ℝ) * (β (Fin.natAdd a k) : ℝ) =
        Nn * ∑ j, (β (Fin.natAdd a (σι j)) : ℝ) * (logOWeights gau O e j : ℝ) := by
      rw [Finset.mul_sum]
      simp only [hεOj]
      exact (Fintype.sum_equiv σι
        (fun j => (Nn : ℝ) * ((β (Fin.natAdd a (σι j)) : ℝ) * (εs (σι j) : ℝ)))
        (fun k => (nE k : ℝ) * (β (Fin.natAdd a k) : ℝ)) (fun j => by rw [hnE]; ring)).symm
    rw [e1, e2, ← mul_add] at hβR
    push_cast at hβR
    have hl : (Nn : ℝ) * (l : ℝ) ≤ Nn * (∑ j, (β (Fin.castAdd _ j) : ℝ) * (w j : ℝ) +
        ∑ j, (β (Fin.natAdd a (σι j)) : ℝ) * (logOWeights gau O e j : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hl hNposR
  have hmapE : (Ideal.span (Set.range e)).map ιO = E := logOFamily_span_eq e
  have hind : IsIndependentModulo e xo Yo uo := by
    intro α β γ h
    have h1 := Ideal.mem_map_of_mem ιO h
    rw [Ideal.map_sup, Ideal.map_pow, hmO, hmapE] at h1
    simp only [map_add, map_sum, map_mul] at h1
    set c' : Fin (a + f) → logCompletion O :=
      Fin.append (fun j => ιO (β j)) (fun k => ιO (γ k)) with hc'def
    have h2 : ∑ i, ιO (α i) * xs (σ i) + ∑ j, c' j * Fin.append Ys us j ∈
        maximalIdeal (logCompletion O) ^ 2 ⊔ E := by
      have hsplit : ∑ j, c' j * Fin.append Ys us j =
          ∑ j, ιO (β j) * Ys j + ∑ k, ιO (γ k) * us k := by
        rw [Fin.sum_univ_add]
        simp [c']
      rw [hsplit]
      have hdm : ∑ i, ιO (α i) * (ιO (xo i) - xs' i) + ∑ j, ιO (β j) * (ιO (Yo j) - Ys j) +
          ∑ k, ιO (γ k) * (ιO (uo k) - us k) ∈ maximalIdeal (logCompletion O) ^ 2 :=
        Ideal.add_mem _ (Ideal.add_mem _
          (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hm2 1 one_pos (hdxo i)))
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hm2 _ (hwR j).1 (hdYo j))))
          (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hduo k))
      have heq : ∑ i, ιO (α i) * xs (σ i) + (∑ j, ιO (β j) * Ys j + ∑ k, ιO (γ k) * us k) =
          (∑ i, ιO (α i) * ιO (xo i) + ∑ j, ιO (β j) * ιO (Yo j) + ∑ k, ιO (γ k) * ιO (uo k)) -
          (∑ i, ιO (α i) * (ιO (xo i) - xs' i) + ∑ j, ιO (β j) * (ιO (Yo j) - Ys j) +
            ∑ k, ιO (γ k) * (ιO (uo k) - us k)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, xs']
        ring
      rw [heq]
      exact Ideal.sub_mem _ h1 (Ideal.mem_sup_left hdm)
    obtain ⟨hα', hc'⟩ := hind' (fun i => ιO (α i)) c' h2
    have hcomapm : ∀ y : O, ιO y ∈ maximalIdeal (logCompletion O) → y ∈ maximalIdeal O :=
      fun y hy => by
        have : y ∈ (maximalIdeal (logCompletion O)).comap ιO := hy
        rwa [IsLocalRing.maximalIdeal_comap] at this
    refine ⟨fun i => hcomapm _ (hα' i), fun j => hcomapm _ ?_, fun k => hcomapm _ ?_⟩
    · have := hc' (Fin.castAdd f j)
      simpa [c'] using this
    · have := hc' (Fin.natAdd a k)
      simpa [c'] using this
  exact ⟨m', a, f, xo, Yo, uo, w, ⟨hwL, hspanO, hdimO, hideal, hcentre, hheq⟩, hind⟩

end Main

end LargeCharacteristic.Mixed
