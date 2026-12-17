import Mathlib
open TensorProduct

universe u v w

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

namespace GenericFreeness

theorem free_of_exact_chain {T N : Type*} [CommRing T] [AddCommGroup N] [Module T N]
    (E F : ℕ → Type w) [∀ j, AddCommGroup (E j)] [∀ j, Module T (E j)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module T (F j)]
    (ι : ∀ j, E j →ₗ[T] N) (hι : ∀ j, Function.Injective (ι j))
    (u : ∀ j, E j →ₗ[T] E (j + 1)) (hu : ∀ j, ι (j + 1) ∘ₗ u j = ι j)
    (p : ∀ j, E (j + 1) →ₗ[T] F j) (hp : ∀ j, Function.Surjective (p j))
    (hex : ∀ j, Function.Exact (u j) (p j))
    (hF : ∀ j, Module.Free T (F j)) (h0 : Module.Free T (E 0))
    (htop : ⨆ j, LinearMap.range (ι j) = ⊤) : Module.Free T N := by
  classical
  rcases subsingleton_or_nontrivial T with hT | hT
  · haveI := Module.subsingleton T N
    infer_instance
  have hsec : ∀ j, ∃ s : F j →ₗ[T] E (j + 1), p j ∘ₗ s = LinearMap.id := fun j =>
    Module.projective_lifting_property (p j) LinearMap.id (hp j)
  choose s hs using hsec
  have hps : ∀ j (y : F j), p j (s j y) = y := fun j y => by
    have := LinearMap.congr_fun (hs j) y
    simpa using this
  have hsinj : ∀ j, Function.Injective (s j) := fun j a b hab => by
    rw [← hps j a, ← hps j b, hab]
  let b0 := Module.Free.chooseBasis T (E 0)
  let bF := fun j => Module.Free.chooseBasis T (F j)
  let C0 : Set N := Set.range (fun i => ι 0 (b0 i))
  let C : ℕ → Set N := fun j => Set.range (fun k => ι (j + 1) (s j (bF j k)))
  let D : ℕ → Set N := fun j => C0 ∪ ⋃ (i : ℕ) (_ : i < j), C i
  have hD : ∀ j, D (j + 1) = D j ∪ C j := by
    intro j
    ext x
    simp only [D, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (h | ⟨i, hi, hx⟩)
      · exact Or.inl (Or.inl h)
      · rcases (show i < j ∨ i = j by omega) with hi' | rfl
        · exact Or.inl (Or.inr ⟨i, hi', hx⟩)
        · exact Or.inr hx
    · rintro ((h | ⟨i, hi, hx⟩) | hx)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, hx⟩
      · exact Or.inr ⟨j, by omega, hx⟩
  have hC0li : LinearIndepOn T id C0 := by
    have h := b0.linearIndependent.map' (ι 0) (LinearMap.ker_eq_bot.2 (hι 0))
    exact (linearIndepOn_id_range_iff h.injective).mpr h
  have hCli : ∀ j, LinearIndepOn T id (C j) := by
    intro j
    have hinj : Function.Injective (ι (j + 1) ∘ₗ s j) := by
      rw [LinearMap.coe_comp]
      exact (hι (j + 1)).comp (hsinj j)
    have h := (bF j).linearIndependent.map' (ι (j + 1) ∘ₗ s j) (LinearMap.ker_eq_bot.2 hinj)
    exact (linearIndepOn_id_range_iff h.injective).mpr h
  have hC0span : Submodule.span T C0 = LinearMap.range (ι 0) := by
    have : C0 = (ι 0) '' Set.range b0 := by
      ext x
      simp [C0]
    rw [this, Submodule.span_image, b0.span_eq, Submodule.map_top]
  have hCspan : ∀ j, Submodule.span T (C j) = Submodule.map (ι (j + 1)) (LinearMap.range (s j)) := by
    intro j
    have : C j = (ι (j + 1) ∘ₗ s j) '' Set.range (bF j) := by
      ext x
      simp [C]
    rw [this, Submodule.span_image, (bF j).span_eq, Submodule.map_top, LinearMap.range_comp]
  have hrange : ∀ j, LinearMap.range (ι j) = Submodule.map (ι (j + 1)) (LinearMap.ker (p j)) := by
    intro j
    rw [← hu j, LinearMap.range_comp, (hex j).linearMap_ker_eq]
  have hdisj : ∀ j, Disjoint (LinearMap.ker (p j)) (LinearMap.range (s j)) := by
    intro j
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    have hy : y = 0 := by
      rw [← hps j y]
      exact LinearMap.mem_ker.1 hx
    simp [hy]
  have hsup : ∀ j, LinearMap.ker (p j) ⊔ LinearMap.range (s j) = ⊤ := by
    intro j
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x - s j (p j x) ∈ LinearMap.ker (p j) := by
      rw [LinearMap.mem_ker, map_sub, hps, sub_self]
    have := Submodule.add_mem_sup hx (LinearMap.mem_range_self (s j) (p j x))
    simpa using this
  have key : ∀ j, LinearIndepOn T id (D j) ∧ Submodule.span T (D j) = LinearMap.range (ι j) := by
    intro j
    induction j with
    | zero =>
      have : D 0 = C0 := by
        ext x
        simp [D]
      rw [this]
      exact ⟨hC0li, hC0span⟩
    | succ j ih =>
      rw [hD j]
      refine ⟨?_, ?_⟩
      · refine ih.1.union (hCli j) ?_
        rw [Set.image_id, Set.image_id, ih.2, hCspan j, hrange j]
        exact Submodule.disjoint_map (hι (j + 1)) (hdisj j)
      · rw [Submodule.span_union, ih.2, hCspan j, hrange j, ← Submodule.map_sup, hsup j,
          Submodule.map_top]
  have hmonoD : Monotone D := monotone_nat_of_le_succ fun j => by
    rw [hD j]
    exact Set.subset_union_left
  have hli : LinearIndepOn T id (⋃ j, D j) :=
    linearIndepOn_iUnion_of_directed hmonoD.directed_le (fun j => (key j).1)
  have hspan : Submodule.span T (⋃ j, D j) = ⊤ := by
    rw [Submodule.span_iUnion, iSup_congr fun j => (key j).2, htop]
  refine Module.Free.of_basis (Module.Basis.mk hli ?_)
  rw [show (Set.range fun x : ↥(⋃ j, D j) => id (x : N)) = ⋃ j, D j by ext; simp]
  exact hspan.ge

variable {R : Type u} [CommRing R]

def IsFreeAway (s : R) (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  Module.Free (Localization.Away s) (Localization.Away s ⊗[R] M)

def IsGenericallyFree (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∃ f : R, f ≠ 0 ∧ ∀ s : R, f ∣ s → IsFreeAway s M

lemma isFreeAway_of_equiv {s : R} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (h : IsFreeAway s M) : IsFreeAway s N := by
  unfold IsFreeAway at h ⊢
  exact Module.Free.of_equiv (e.baseChange R (Localization.Away s) M N)

lemma isFreeAway_of_subsingleton (s : R) (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsFreeAway s M := by
  unfold IsFreeAway
  haveI : Subsingleton (Localization.Away s ⊗[R] M) := by
    refine ⟨fun x y => ?_⟩
    have h : ∀ z : Localization.Away s ⊗[R] M, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h x, h y]
  infer_instance

lemma isFreeAway_of_chain (s : R) {B M : Type*} [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M] (N : ℕ → Submodule B M) (hmono : ∀ j, N j ≤ N (j + 1))
    (htop : ⨆ j, N j = ⊤) (h0 : IsFreeAway s (N 0))
    (hstep : ∀ j, IsFreeAway s (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype)) : IsFreeAway s M := by
  have hmono' : Monotone N := monotone_nat_of_le_succ hmono
  let ι : ∀ j, (Localization.Away s ⊗[R] ↥(N j)) →ₗ[Localization.Away s] (Localization.Away s ⊗[R] M) :=
    fun j => ((N j).subtype.restrictScalars R).baseChange (Localization.Away s)
  let u : ∀ j, (Localization.Away s ⊗[R] ↥(N j)) →ₗ[Localization.Away s]
      (Localization.Away s ⊗[R] ↥(N (j + 1))) :=
    fun j => ((Submodule.inclusion (hmono j)).restrictScalars R).baseChange (Localization.Away s)
  let p : ∀ j, (Localization.Away s ⊗[R] ↥(N (j + 1))) →ₗ[Localization.Away s]
      (Localization.Away s ⊗[R] (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype)) :=
    fun j => (((N j).comap (N (j + 1)).subtype).mkQ.restrictScalars R).baseChange (Localization.Away s)
  have hι : ∀ j, Function.Injective (ι j) := fun j => by
    simp only [ι]
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hu : ∀ j, ι (j + 1) ∘ₗ u j = ι j := fun j => by
    have hc : ((N (j + 1)).subtype.restrictScalars R) ∘ₗ ((Submodule.inclusion (hmono j)).restrictScalars R) =
        (N j).subtype.restrictScalars R := LinearMap.ext fun _ => rfl
    simp only [ι, u]
    rw [← LinearMap.baseChange_comp, hc]
  have hq : ∀ j, Function.Surjective (((N j).comap (N (j + 1)).subtype).mkQ.restrictScalars R) := by
    intro j
    rw [LinearMap.coe_restrictScalars]
    exact Submodule.mkQ_surjective _
  have hp : ∀ j, Function.Surjective (p j) := fun j => by
    simp only [p]
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective _ (hq j)
  have hex0 : ∀ j, Function.Exact ((Submodule.inclusion (hmono j)).restrictScalars R)
      (((N j).comap (N (j + 1)).subtype).mkQ.restrictScalars R) := by
    intro j y
    constructor
    · intro hy
      have hy' : y ∈ (N j).comap (N (j + 1)).subtype := (Submodule.Quotient.mk_eq_zero _).1 hy
      exact ⟨⟨y, hy'⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 z.2
  have hex : ∀ j, Function.Exact (u j) (p j) := fun j => by
    simp only [u, p]
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact _ (hex0 j) (hq j)
  have htop' : ⨆ j, LinearMap.range (ι j) = ⊤ := by
    refine eq_top_iff.2 fun x hx0 => ?_
    clear hx0
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a m =>
      have hm : m ∈ ⨆ j, N j := htop ▸ Submodule.mem_top
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed N hmono'.directed_le).1 hm
      exact Submodule.mem_iSup_of_mem j ⟨a ⊗ₜ ⟨m, hj⟩, by simp [ι]⟩
    | add x y hx hy => exact add_mem hx hy
  exact free_of_exact_chain (T := Localization.Away s) (E := fun j => Localization.Away s ⊗[R] ↥(N j))
    (F := fun j => Localization.Away s ⊗[R] (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype))
    ι hι u hu p hp hex hstep h0 htop'

lemma isFreeAway_quotient_bot (s : R) : IsFreeAway s (R ⧸ (⊥ : Ideal R)) := by
  haveI : Module.Free (Localization.Away s) (Localization.Away s ⊗[R] R) := inferInstance
  exact isFreeAway_of_equiv (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).symm this

private lemma subsingleton_away_tensor_of_smul_eq_zero {s : R} {M : Type*} [AddCommGroup M]
    [Module R M] (h : ∀ m : M, s • m = 0) : Subsingleton (Localization.Away s ⊗[R] M) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : Localization.Away s ⊗[R] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m =>
      have e : a = s • (a * IsLocalization.Away.invSelf s) := by
        rw [Algebra.smul_def, ← mul_assoc, mul_comm _ a, mul_assoc, IsLocalization.Away.mul_invSelf,
          mul_one]
      rw [e, TensorProduct.smul_tmul, h, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [key x, key y]

lemma isGenericallyFree_quotient [IsDomain R] (I : Ideal R) : IsGenericallyFree R (R ⧸ I) := by
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨1, one_ne_zero, fun s _ => isFreeAway_quotient_bot s⟩
  · obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    refine ⟨f, hf0, fun s hs => ?_⟩
    obtain ⟨c, rfl⟩ := hs
    have hsI : f * c ∈ I := I.mul_mem_right c hfI
    have hann : ∀ q : R ⧸ I, (f * c) • q = 0 := by
      intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have e : (f * c) • Ideal.Quotient.mk I r = Ideal.Quotient.mk I (f * c * r) := rfl
      rw [e, Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right r hsI
    haveI := subsingleton_away_tensor_of_smul_eq_zero hann
    unfold IsFreeAway
    infer_instance

private lemma isGenericallyFree_of_linearEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (h : IsGenericallyFree R M) :
    IsGenericallyFree R N := by
  obtain ⟨f, hf, H⟩ := h
  exact ⟨f, hf, fun s hs => isFreeAway_of_equiv e (H s hs)⟩

lemma isGenericallyFree_of_cyclic [IsDomain R] (Q : Type*) [AddCommGroup Q] [Module R Q] (y : Q)
    (hy : Submodule.span R {y} = ⊤) : IsGenericallyFree R Q := by
  let φ : R →ₗ[R] Q := LinearMap.toSpanSingleton R Q y
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hy]
  exact isGenericallyFree_of_linearEquiv (φ.quotKerEquivOfSurjective hφ)
    (isGenericallyFree_quotient (LinearMap.ker φ))

lemma isGenericallyFree_of_finite [IsDomain R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsGenericallyFree R M := by
  classical
  obtain ⟨n, gens, hgens⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let g : ℕ → M := fun j => if h : j < n then gens ⟨j, h⟩ else 0
  let N : ℕ → Submodule R M := fun j => Submodule.span R (g '' Set.Iio j)
  have hNsucc : ∀ j, N (j + 1) = Submodule.span R (insert (g j) (g '' Set.Iio j)) := by
    intro j
    simp only [N]
    congr 1
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a < j + 1 := ha
      rcases (show a < j ∨ a = j by omega) with h | rfl
      · exact Or.inr ⟨a, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨j, show j < j + 1 by omega, rfl⟩
      · exact ⟨a, show a < j + 1 from Nat.lt_succ_of_lt ha, rfl⟩
  have hgmem : ∀ j, g j ∈ N (j + 1) := fun j =>
    Submodule.subset_span ⟨j, show j < j + 1 by omega, rfl⟩
  have hmono : ∀ j, N j ≤ N (j + 1) := fun j =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ j)))
  have htop : ⨆ j, N j = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgens]
    refine le_trans ?_ (le_iSup N n)
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, i.2, by simp [g, i.2]⟩
  have hcyc : ∀ j, Submodule.span R {(Submodule.Quotient.mk (p := (N j).comap (N (j + 1)).subtype)
      (⟨g j, hgmem j⟩ : ↥(N (j + 1))))} = ⊤ := by
    intro j
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx' := hx
    rw [hNsucc j, Submodule.mem_span_insert] at hx'
    obtain ⟨r, z, hz, hxz⟩ := hx'
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap]
    have hsub : ((N (j + 1)).subtype (⟨x, hx⟩ - r • ⟨g j, hgmem j⟩) : M) = z := by
      simp [hxz]
    rw [hsub]
    exact hz
  have hgf : ∀ j, IsGenericallyFree R (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype) :=
    fun j => isGenericallyFree_of_cyclic _ _ (hcyc j)
  choose f hf0 hf using hgf
  refine ⟨∏ j ∈ Finset.range n, f j, Finset.prod_ne_zero_iff.2 fun j _ => hf0 j, fun s hs => ?_⟩
  refine isFreeAway_of_chain (B := R) s N hmono htop ?_ ?_
  · have h0 : N 0 = ⊥ := by simp [N]
    haveI : Subsingleton ↥(N 0) := by rw [h0]; infer_instance
    exact isFreeAway_of_subsingleton s _
  · intro j
    by_cases hj : j < n
    · exact hf j s (dvd_trans (Finset.dvd_prod_of_mem f (Finset.mem_range.2 hj)) hs)
    · have hg0 : g j = 0 := by simp [g, hj]
      have hsub : ∀ q : ↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype, q = 0 := by
        intro q
        have hq : q ∈ Submodule.span R {(Submodule.Quotient.mk (p := (N j).comap (N (j + 1)).subtype)
            (⟨g j, hgmem j⟩ : ↥(N (j + 1))))} := by
          rw [hcyc j]
          exact Submodule.mem_top
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have h0' : (⟨g j, hgmem j⟩ : ↥(N (j + 1))) = 0 := Subtype.ext hg0
        rw [h0', Submodule.Quotient.mk_zero, smul_zero]
      haveI : Subsingleton (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype) :=
        ⟨fun a b => by rw [hsub a, hsub b]⟩
      exact isFreeAway_of_subsingleton s _

lemma isGenericallyFree_of_adjoin_singleton [IsDomain R] {B S : Type*} [CommRing B] [IsNoetherianRing B] [Algebra R B]
    [CommRing S] [Algebra B S] (x : S) (hx : Algebra.adjoin B {x} = ⊤)
    (M : Type v) [AddCommGroup M] [Module S M] [Module B M] [Module R M]
    [IsScalarTower B S M] [IsScalarTower R B M] [Module.Finite S M]
    (H : ∀ (Q : Type v) [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
      [Module.Finite B Q], IsGenericallyFree R Q) : IsGenericallyFree R M := by
  classical
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule S M).FG)
  let gen : ℕ → Set M := fun j => {y | ∃ i < j, ∃ g ∈ G, y = x ^ i • g}
  let N : ℕ → Submodule B M := fun j => Submodule.span B (gen j)
  have hcomm : ∀ (t : S) (b : B) (y : M), t • (b • y) = b • (t • y) := by
    intro t b y
    rw [← algebraMap_smul S b y, ← algebraMap_smul S b (t • y), smul_smul, smul_smul, mul_comm]
  have hxN : ∀ j, ∀ y ∈ N j, x • y ∈ N (j + 1) := by
    intro j y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, g, hg, rfl⟩ := hy
      exact Submodule.subset_span ⟨i + 1, by omega, g, hg, by rw [pow_succ', mul_smul]⟩
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul b y _ hy => rw [hcomm]; exact Submodule.smul_mem _ b hy
  have hpowN1 : ∀ j, ∀ y ∈ N 1, x ^ j • y ∈ N (j + 1) := by
    intro j
    induction j with
    | zero => intro y hy; simpa using hy
    | succ j ih => intro y hy; rw [pow_succ', mul_smul]; exact hxN _ _ (ih y hy)
  have hdecomp : ∀ j, ∀ z ∈ N (j + 1), ∃ y ∈ N 1, z - x ^ j • y ∈ N j := by
    intro j z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, g, hg, rfl⟩ := hz
      by_cases hij : i < j
      · refine ⟨0, zero_mem _, ?_⟩
        have hmem : x ^ i • g ∈ N j := Submodule.subset_span ⟨i, hij, g, hg, rfl⟩
        simpa using hmem
      · have hij' : i = j := by omega
        subst hij'
        exact ⟨g, Submodule.subset_span ⟨0, by omega, g, hg, by simp⟩, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨y1, hy1, h1⟩ := hz
      obtain ⟨y2, hy2, h2⟩ := hw
      refine ⟨y1 + y2, add_mem hy1 hy2, ?_⟩
      have := add_mem h1 h2
      rwa [smul_add, show z + w - (x ^ j • y1 + x ^ j • y2) = (z - x ^ j • y1) + (w - x ^ j • y2) by
        abel]
    | smul b z _ hz =>
      obtain ⟨y, hy, h⟩ := hz
      refine ⟨b • y, Submodule.smul_mem _ b hy, ?_⟩
      rw [hcomm, ← smul_sub]
      exact Submodule.smul_mem _ b h
  have hgenfin : ∀ j, (gen j).Finite := by
    intro j
    refine Set.Finite.subset (((Set.finite_Iio j).prod G.finite_toSet).image
      (fun q : ℕ × M => x ^ q.1 • q.2)) ?_
    rintro y ⟨i, hi, g, hg, rfl⟩
    exact ⟨(i, g), ⟨hi, hg⟩, rfl⟩
  have hNfin : ∀ j, Module.Finite B ↥(N j) := fun j =>
    Module.Finite.iff_fg.2 (Submodule.fg_span (hgenfin j))
  let mulx : ∀ j, ↥(N 1) →ₗ[B] ↥(N (j + 1)) := fun j =>
    { toFun := fun y => ⟨x ^ j • (y : M), hpowN1 j y y.2⟩
      map_add' := fun y z => by
        ext
        simp [smul_add]
      map_smul' := fun b y => by
        ext
        simp [hcomm] }
  let ψ : ∀ j, ↥(N 1) →ₗ[B] (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype) := fun j =>
    ((N j).comap (N (j + 1)).subtype).mkQ ∘ₗ mulx j
  have hψ : ∀ j, Function.Surjective (ψ j) := by
    intro j q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, hzy⟩ := hdecomp j z z.2
    refine ⟨⟨y, hy⟩, ?_⟩
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    have hc : ((N (j + 1)).subtype (mulx j ⟨y, hy⟩ - z) : M) = -((z : M) - x ^ j • y) := by
      simp [mulx]
    rw [hc]
    exact neg_mem hzy
  have hK : ∀ j (y : ↥(N 1)), y ∈ LinearMap.ker (ψ j) ↔ x ^ j • (y : M) ∈ N j := by
    intro j y
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (mulx j y) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  have hKmono : Monotone (fun j => LinearMap.ker (ψ j)) := by
    refine monotone_nat_of_le_succ fun j y hy => ?_
    have hy' := (hK j y).1 hy
    refine (hK (j + 1) y).2 ?_
    rw [pow_succ', mul_smul]
    exact hxN j _ hy'
  haveI : Module.Finite B ↥(N 1) := hNfin 1
  haveI : IsNoetherian B ↥(N 1) := isNoetherian_of_isNoetherianRing_of_finite B ↥(N 1)
  obtain ⟨j0, hj0⟩ := (monotone_stabilizes_iff_noetherian (R := B) (M := ↥(N 1))).2 inferInstance
    ⟨fun j => LinearMap.ker (ψ j), hKmono⟩
  have hQfin : ∀ j, Module.Finite B (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype) := fun j => by
    haveI := hNfin (j + 1)
    exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hgf : ∀ j, IsGenericallyFree R (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype) := fun j => by
    haveI := hQfin j
    exact H _
  choose f hf0 hf using hgf
  have hmono : ∀ j, N j ≤ N (j + 1) := fun j => Submodule.span_mono (by
    rintro y ⟨i, hi, g, hg, rfl⟩
    exact ⟨i, by omega, g, hg, rfl⟩)
  have hmono' : Monotone N := monotone_nat_of_le_succ hmono
  have hmemP : ∀ y, y ∈ ⨆ j, N j ↔ ∃ j, y ∈ N j := fun y =>
    Submodule.mem_iSup_of_directed N hmono'.directed_le
  let T : Subalgebra B S :=
    { carrier := {t | ∀ y ∈ ⨆ j, N j, t • y ∈ ⨆ j, N j}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        intro y hy
        rw [mul_smul]
        exact ha _ (hb y hy)
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        intro y hy
        rw [add_smul]
        exact add_mem (ha y hy) (hb y hy)
      algebraMap_mem' := by
        intro b
        simp only [Set.mem_ofPred_eq]
        intro y hy
        rw [algebraMap_smul]
        exact Submodule.smul_mem _ b hy }
  have hxT : x ∈ T := by
    show ∀ y ∈ ⨆ j, N j, x • y ∈ ⨆ j, N j
    intro y hy
    obtain ⟨j, hj⟩ := (hmemP y).1 hy
    exact (hmemP _).2 ⟨j + 1, hxN j y hj⟩
  have hTall : ∀ t : S, ∀ y ∈ ⨆ j, N j, t • y ∈ ⨆ j, N j := by
    intro t
    have ht : t ∈ T := Algebra.adjoin_le (Set.singleton_subset_iff.2 hxT) (hx ▸ Algebra.mem_top)
    exact ht
  have htop : ⨆ j, N j = ⊤ := by
    refine eq_top_iff.2 fun m hm0 => ?_
    clear hm0
    have hm : m ∈ Submodule.span S (G : Set M) := hG ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem g hg => exact (hmemP g).2 ⟨1, Submodule.subset_span ⟨0, by omega, g, hg, by simp⟩⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul t a _ ha => exact hTall t a ha
  refine ⟨∏ j ∈ Finset.range (j0 + 1), f j, Finset.prod_ne_zero_iff.2 fun j _ => hf0 j,
    fun s hs => ?_⟩
  have hdiv : ∀ j ≤ j0, f j ∣ s := fun j hj =>
    dvd_trans (Finset.dvd_prod_of_mem f (Finset.mem_range.2 (by omega))) hs
  refine isFreeAway_of_chain s N hmono htop ?_ ?_
  · have h0 : N 0 = ⊥ := by
      simp only [N]
      rw [Submodule.span_eq_bot]
      rintro y ⟨i, hi, -⟩
      omega
    haveI : Subsingleton ↥(N 0) := by rw [h0]; infer_instance
    exact isFreeAway_of_subsingleton s _
  · intro j
    by_cases hj : j ≤ j0
    · exact hf j s (hdiv j hj)
    · have hK' : LinearMap.ker (ψ j0) = LinearMap.ker (ψ j) := hj0 j (by omega)
      let e : (↥(N (j + 1)) ⧸ (N j).comap (N (j + 1)).subtype) ≃ₗ[B]
          (↥(N (j0 + 1)) ⧸ (N j0).comap (N (j0 + 1)).subtype) :=
        ((ψ j).quotKerEquivOfSurjective (hψ j)).symm ≪≫ₗ
          Submodule.quotEquivOfEq _ _ hK'.symm ≪≫ₗ (ψ j0).quotKerEquivOfSurjective (hψ j0)
      exact isFreeAway_of_equiv (e.restrictScalars R).symm (hf j0 s (hdiv j0 le_rfl))

theorem isGenericallyFree_mvPolynomial [IsDomain R] [IsNoetherianRing R] (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module (MvPolynomial (Fin n) R) M] [Module R M]
      [IsScalarTower R (MvPolynomial (Fin n) R) M] [Module.Finite (MvPolynomial (Fin n) R) M],
      IsGenericallyFree R M := by
  induction n with
  | zero =>
    intro M _ _ _ _ _
    haveI : Module.Finite R (MvPolynomial (Fin 0) R) :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toLinearEquiv
    haveI : Module.Finite R M := Module.Finite.trans (MvPolynomial (Fin 0) R) M
    exact isGenericallyFree_of_finite M
  | succ n ih =>
    intro M _ _ _ _ _
    letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R) :=
      (MvPolynomial.rename Fin.castSucc :
        MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R).toRingHom.toAlgebra
    letI : Module (MvPolynomial (Fin n) R) M :=
      Module.compHom M (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R))
    haveI : IsScalarTower (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R) M :=
      ⟨fun b t m => by
        rw [Algebra.smul_def, mul_smul]
        rfl⟩
    haveI : IsScalarTower R (MvPolynomial (Fin n) R) M :=
      ⟨fun r b m => by
        show (MvPolynomial.rename Fin.castSucc (r • b) : MvPolynomial (Fin (n + 1)) R) • m =
          r • ((MvPolynomial.rename Fin.castSucc b : MvPolynomial (Fin (n + 1)) R) • m)
        rw [map_smul, smul_assoc]⟩
    have hXi : ∀ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈
        Algebra.adjoin (MvPolynomial (Fin n) R) {(MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)} := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Algebra.subset_adjoin rfl
      · have h := Subalgebra.algebraMap_mem (Algebra.adjoin (MvPolynomial (Fin n) R)
          {(MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)}) (MvPolynomial.X j : MvPolynomial (Fin n) R)
        have e : algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R) (MvPolynomial.X j) =
            MvPolynomial.X (Fin.castSucc j) := MvPolynomial.rename_X _ _
        rwa [e] at h
    refine isGenericallyFree_of_adjoin_singleton (B := MvPolynomial (Fin n) R)
      (S := MvPolynomial (Fin (n + 1)) R)
      (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ?_ M ?_
    · refine eq_top_iff.2 fun q _ => ?_
      refine MvPolynomial.induction_on q ?_ ?_ ?_
      · intro a
        have h := Subalgebra.algebraMap_mem (Algebra.adjoin (MvPolynomial (Fin n) R)
          {(MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)}) (MvPolynomial.C a : MvPolynomial (Fin n) R)
        have e : algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R) (MvPolynomial.C a) =
            MvPolynomial.C a := MvPolynomial.rename_C _ _
        rwa [e] at h
      · intro a b ha hb
        exact add_mem ha hb
      · intro a i ha
        exact mul_mem ha (hXi i)
    · intro Q _ _ _ _ _
      exact ih Q

end GenericFreeness

open GenericFreeness in
theorem exists_free_away_of_finite_module {R A M : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [Module.Finite A M] :
    ∃ f : R, f ≠ 0 ∧ Module.Free (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType R A)
  letI : Algebra (MvPolynomial (Fin n) R) A := φ.toRingHom.toAlgebra
  letI : Module (MvPolynomial (Fin n) R) M :=
    Module.compHom M (algebraMap (MvPolynomial (Fin n) R) A)
  haveI : IsScalarTower R (MvPolynomial (Fin n) R) M :=
    ⟨fun r q m => by
      show (φ (r • q)) • m = r • (φ q • m)
      rw [map_smul, smul_assoc]⟩
  haveI : IsScalarTower (MvPolynomial (Fin n) R) A M :=
    ⟨fun q a m => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
  haveI : Module.Finite (MvPolynomial (Fin n) R) A :=
    Module.Finite.of_surjective (Algebra.linearMap (MvPolynomial (Fin n) R) A) hφ
  haveI : Module.Finite (MvPolynomial (Fin n) R) M := Module.Finite.trans A M
  obtain ⟨f, hf0, hf⟩ := isGenericallyFree_mvPolynomial (R := R) n M
  refine ⟨f, hf0, ?_⟩
  haveI : Module.Free (Localization.Away f) (Localization.Away f ⊗[R] M) := hf f dvd_rfl
  exact Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).equiv

theorem exists_flat_away {R A : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] :
    ∃ f : R, f ≠ 0 ∧ Module.Flat R (Localization.Away (algebraMap R A f)) := by
  obtain ⟨f, hf0, hfree⟩ := exists_free_away_of_finite_module (R := R) (A := A) (M := A)
  refine ⟨f, hf0, ?_⟩
  haveI : Module.Flat (Localization.Away f) (LocalizedModule (Submonoid.powers f) A) :=
    Module.Flat.of_free
  haveI : Module.Flat R (LocalizedModule (Submonoid.powers f) A) :=
    Module.Flat.trans R (Localization.Away f) _
  haveI hloc : IsLocalizedModule (Submonoid.powers f)
      (IsScalarTower.toAlgHom R A (Localization.Away (algebraMap R A f))).toLinearMap := by
    rw [isLocalizedModule_iff_isLocalization, Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    infer_instance
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.iso (Submonoid.powers f)
    (IsScalarTower.toAlgHom R A (Localization.Away (algebraMap R A f))).toLinearMap).symm

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
