import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Together.Embedded.Dilatation
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Snc
import Desingularization.HironakaResolution.Schemes.IdealSheafData

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

set_option linter.style.haveILetI false

namespace Together.Embedded.ThirdBlowup

open Desingularization

structure SectionPackage {M M₂ : Scheme.{u}} (E X Z : Closeds M) (π : M₂ ⟶ M) (K H N : ℕ) (w : M₂) where
  U : M₂.affineOpens
  hw : w ∈ U.1
  s : Γ(M₂, U.1)
  hs : s ∈ nonZeroDivisors Γ(M₂, U.1)
  hZ : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal U = Ideal.span {s}
  m : ℕ
  g : Fin m → Γ(M₂, U.1)
  i₀ : Fin m
  hgs : g i₀ = s ^ N
  hX : ((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal U = dilatationCenter g i₀
  p : Ideal Γ(M₂, U.1)
  hp : p.IsPrime
  hP : idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w =
    p.map (M₂.presheaf.germ U.1 w hw).hom
  hpq : p ≤ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hsp : s ∉ p
  hg : ∀ j, j ≠ i₀ → g j ∈ p
  hk : ∀ r ∈ p, s ^ K * r ∈ dilatationCenter g i₀
  Y : Finset (Fin m)
  hY : i₀ ∉ Y
  ht : ∀ j, j ≠ i₀ → j ∉ Y → s ^ H * g j ∈ p * dilatationCenter g i₀
  hYp : (Y.card : ℕ∞) ≤ p.height
  e : ℕ
  x : Fin e → Γ(M₂, U.1)
  hPprime : (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w).IsPrime
  hx : ∃ _ : IsLocalRing (M₂.presheaf.stalk w ⧸
      idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w),
    IsRegularSystemOfParameters (M₂.presheaf.stalk w ⧸
      idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w) e
      (fun j => Ideal.Quotient.mk _ (M₂.presheaf.germ U.1 w hw (x j)))
  a : Fin e → ℕ
  u₀ : Γ(M₂, U.1)
  d₀ : Γ(M₂, U.1)
  hu₀ : u₀ ∉ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hd₀ : d₀ ∉ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hsx : d₀ * s - u₀ * ∏ i, x i ^ a i ∈ p
  r : ℕ
  ε : Fin r → Γ(M₂, U.1)
  b : Fin r → Fin e → ℕ
  ι : Fin r → Fin e
  hι : Function.Injective ι
  hιa : ∀ l, a (ι l) = 0
  hb : ∀ l i, b l i ≤ H * a i
  uε : Fin r → Γ(M₂, U.1)
  dε : Fin r → Γ(M₂, U.1)
  huε : ∀ l, uε l ∉ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hdε : ∀ l, dε l ∉ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hε : ∀ l, dε l * ε l - uε l * (∏ i, x i ^ b l i) * x (ι l) ∈ p
  r₀ : ℕ
  ε₀ : Fin r₀ → Γ(M₂, U.1)
  b₀ : Fin r₀ → Fin e → ℕ
  hb₀ : ∀ l i, b₀ l i ≤ H * a i
  uε₀ : Fin r₀ → Γ(M₂, U.1)
  dε₀ : Fin r₀ → Γ(M₂, U.1)
  huε₀ : ∀ l, uε₀ l ∉ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hdε₀ : ∀ l, dε₀ l ∉ (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
  hε₀ : ∀ l, dε₀ l * ε₀ l - uε₀ l * ∏ i, x i ^ b₀ l i ∈ p
  hE : ∀ (y : M₂) (hy : y ∈ U.1), π.base y ∈ (E : Set M) ↔
    (∏ l, ε l) * (∏ l, ε₀ l) ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal

section PackageHelpers

variable {A : Type u} [CommRing A]

theorem pk_exists_unit_of_span_eq {a b : A} (ha : a ∈ nonZeroDivisors A)
    (h : Ideal.span {a} = Ideal.span {b}) : ∃ v : Aˣ, a = v * b := by
  have hab : a ∈ Ideal.span {b} := h ▸ Ideal.mem_span_singleton_self a
  have hba : b ∈ Ideal.span {a} := h.symm ▸ Ideal.mem_span_singleton_self b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hab
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hba
  have h1 : (c * d - 1) * a = 0 := by
    calc (c * d - 1) * a = c * (d * a) - a := by ring
      _ = 0 := by rw [hd, hc, sub_self]
  have hcd : c * d = 1 := sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp h1)
  exact ⟨⟨c, d, hcd, by rw [mul_comm]; exact hcd⟩, hc.symm⟩

theorem pk_isUnit_of_isUnit_mk {R : Type u} [CommRing R] [IsLocalRing R] (P : Ideal R) (hP : P ≠ ⊤) {r : R}
    (h : IsUnit (Ideal.Quotient.mk P r)) : IsUnit r := by
  by_contra hr
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨v', rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq] at hv
  have h1 : r * v' - 1 ∈ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hP hv
  have h2 : r * v' ∈ IsLocalRing.maximalIdeal R :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal r).mpr hr)
  have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have := Ideal.sub_mem _ h2 h1
    simpa using this
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

theorem pk_map_eq_of_isUnit (q : Ideal A) [q.IsPrime] (Ap : Type u) [CommRing Ap] [Algebra A Ap]
    [IsLocalization.AtPrime Ap q] (I J : Ideal A) (hI : I.FG) (hJ : J.FG)
    (hIJ : I.map (algebraMap A Ap) = J.map (algebraMap A Ap)) :
    ∃ t ∉ q, ∀ (B : Type u) [CommRing B] (φ : A →+* B), IsUnit (φ t) → I.map φ = J.map φ := by
  classical
  obtain ⟨G, rfl⟩ := hI
  obtain ⟨G', rfl⟩ := hJ
  have h1 : ∀ g ∈ G, ∃ s ∈ q.primeCompl, s * g ∈ Ideal.span (G' : Set A) := by
    intro g hg
    have : algebraMap A Ap g ∈ (Ideal.span (G' : Set A)).map (algebraMap A Ap) := by
      rw [← hIJ]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := q.primeCompl) (S := Ap) _ g).mp this
  have h2 : ∀ g ∈ G', ∃ s ∈ q.primeCompl, s * g ∈ Ideal.span (G : Set A) := by
    intro g hg
    have : algebraMap A Ap g ∈ (Ideal.span (G : Set A)).map (algebraMap A Ap) := by
      rw [hIJ]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := q.primeCompl) (S := Ap) _ g).mp this
  choose! s hsp hs using h1
  choose! s' hsp' hs' using h2
  refine ⟨(∏ g ∈ G, s g) * ∏ g ∈ G', s' g, ?_, ?_⟩
  · exact q.primeCompl.mul_mem (q.primeCompl.prod_mem fun g hg => hsp g hg)
      (q.primeCompl.prod_mem fun g hg => hsp' g hg)
  · intro B _ φ ht
    have hunit : ∀ a, a ∣ (∏ g ∈ G, s g) * ∏ g ∈ G', s' g → IsUnit (φ a) :=
      fun a ha => isUnit_of_dvd_unit (map_dvd _ ha) ht
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hu := hunit (s g) (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem s hg) _)
      rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hs g hg)
    · rw [Ideal.map_span φ (G' : Set A), Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hu := hunit (s' g) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem s' hg) _)
      rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hs' g hg)

theorem pk_span_range_mul_units {R : Type u} [CommRing R] {ι : Type*} (v w' : ι → R) (hw : ∀ i, IsUnit (w' i)) :
    Ideal.span (Set.range fun i => v i * w' i) = Ideal.span (Set.range v) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (Ideal.mul_unit_mem_iff_mem _ (hw i)).mp (Ideal.subset_span ⟨i, rfl⟩)

theorem pk_range_append {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left f g i).symm⟩
    | right i => exact Or.inr ⟨i, (Fin.append_right f g i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd n i, Fin.append_left f g i⟩
    · exact ⟨Fin.natAdd m i, Fin.append_right f g i⟩

theorem pk_stalkMap_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (x : X)
    (hx : x ∈ V) (h : f.base x ∈ U) (r : Γ(Y, U)) :
    (f.stalkMap x).hom (Y.presheaf.germ U (f.base x) h r) = X.presheaf.germ V x hx (f.appLE U V e r) := by
  have key : Y.presheaf.germ U (f.base x) h ≫ f.stalkMap x = f.appLE U V e ≫ X.presheaf.germ V x hx := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  exact congrArg (fun φ => φ.hom r) key

theorem pk_map_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V V' : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (i : V' ≤ V)
    (r : Γ(Y, U)) :
    (X.presheaf.map (homOfLE i).op).hom (f.appLE U V e r) = f.appLE U V' (i.trans e) r := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem pk_primeIdealOf_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.germ U x hx).hom := by
  rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint]
  rfl

theorem pk_clear {A R : Type u} [CommRing A] [CommRing R] (L : A →+* R) (P : Ideal R) {e : ℕ} (X : Fin e → R)
    (Nm Dn : Fin e → A) (hND : ∀ i, X i * L (Dn i) = L (Nm i)) (k : Fin e → ℕ) (o : Option (Fin e)) (v : R)
    (α β : A) (hαβ : v * L β = L α) (ζ : R) (εA : A) (hζ : L εA = ζ)
    (h : ζ - v * (∏ i, X i ^ k i) * o.elim 1 X ∈ P) :
    L (β * (∏ i, Dn i ^ k i) * o.elim 1 Dn * εA - α * (∏ i, Nm i ^ k i) * o.elim 1 Nm) ∈ P := by
  have hN : (∏ i, L (Nm i) ^ k i) = (∏ i, L (Dn i) ^ k i) * ∏ i, X i ^ k i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, ← hND, mul_comm]
  have ho : L (o.elim 1 Nm) = L (o.elim 1 Dn) * o.elim 1 X := by
    cases o with
    | none => simp
    | some j => simp [← hND, mul_comm]
  have key : L (β * (∏ i, Dn i ^ k i) * o.elim 1 Dn * εA - α * (∏ i, Nm i ^ k i) * o.elim 1 Nm) =
      (L β * (∏ i, L (Dn i) ^ k i) * L (o.elim 1 Dn)) * (ζ - v * (∏ i, X i ^ k i) * o.elim 1 X) := by
    simp only [map_sub, map_mul, map_prod, map_pow]
    linear_combination (L β * (∏ i, L (Dn i) ^ k i) * L (o.elim 1 Dn)) * hζ
      + ((∏ i, L (Nm i) ^ k i) * L (o.elim 1 Nm)) * hαβ
      - (v * L β * L (o.elim 1 Nm)) * hN - (v * L β * (∏ i, L (Dn i) ^ k i) * ∏ i, X i ^ k i) * ho
  rw [key]
  exact Ideal.mul_mem_left _ _ h

theorem pk_snoc_image {α : Type*} {m : ℕ} (g : Fin m → α) (z : α) :
    (Fin.snoc g z : Fin (m + 1) → α) '' {j | j ≠ Fin.last m} = Set.range g := by
  ext a
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, (Fin.castSucc_lt_last i).ne, by simp⟩

end PackageHelpers

theorem exists_sectionPackage {M M₂ : Scheme.{u}} (E X Z : Closeds M) (π : M₂ ⟶ M) [IsLocallyNoetherian M₂]
    (hcart : IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap π)) (K H N : ℕ) (hN : K + H < N)
    (w : M₂) (hw : DilatationReadyAt E X Z π K H w) : Nonempty (SectionPackage E X Z π K H N w) := by
  classical
  set P := idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w with hPdef
  set IX := idealAt ((Scheme.IdealSheafData.vanishingIdeal X).comap π) w with hIXdef
  obtain ⟨s₀, hs₀, hs₀Z, hs₀P, hPp, hIXP, hsk, c, d, y, t, hyt, hst, hreg, hxd⟩ := hw
  obtain ⟨e, x, a, u, hxr, hu, hsu, UE, hwE, n, f, S, b, ι, -, hEid, hv, hb, hιa, hιi⟩ := hxd
  haveI := hPp

  obtain ⟨Uc, σ, hwc, hσ, hZc⟩ := hcart w
  have hwV : w ∈ π ⁻¹ᵁ UE.1 ⊓ Uc.1 := ⟨hwE, hwc⟩
  obtain ⟨f₁, hf₁V, hwf₁⟩ := Uc.2.exists_basicOpen_le (V := π ⁻¹ᵁ UE.1 ⊓ Uc.1) ⟨w, hwV⟩ hwc
  set U₁ : M₂.affineOpens := M₂.affineBasicOpen f₁ with hU₁def
  have hU₁E : U₁.1 ≤ π ⁻¹ᵁ UE.1 := fun z hz => (hf₁V hz).1
  have hw₁ : w ∈ U₁.1 := hwf₁
  set σ₁ : Γ(M₂, U₁.1) := (M₂.presheaf.map (homOfLE (M₂.basicOpen_le f₁)).op).hom σ with hσ₁def
  have hZ₁ : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal U₁ = Ideal.span {σ₁} := by
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _ Uc f₁, hZc, Ideal.map_span, Set.image_singleton]
    rfl
  have hσ₁ : σ₁ ∈ nonZeroDivisors Γ(M₂, U₁.1) := by
    letI : Algebra Γ(M₂, Uc.1) Γ(M₂, U₁.1) := (M₂.presheaf.map (homOfLE (M₂.basicOpen_le f₁)).op).hom.toAlgebra
    have : IsLocalization.Away f₁ Γ(M₂, U₁.1) := Uc.2.isLocalization_basicOpen f₁
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f₁) Γ(M₂, U₁.1) hσ

  haveI : IsNoetherianRing Γ(M₂, U₁.1) := IsLocallyNoetherian.component_noetherian U₁
  letI : Algebra Γ(M₂, U₁.1) (M₂.presheaf.stalk w) := M₂.presheaf.algebra_section_stalk ⟨w, hw₁⟩
  haveI hlocA : IsLocalization.AtPrime (M₂.presheaf.stalk w) (U₁.2.primeIdealOf ⟨w, hw₁⟩).asIdeal :=
    U₁.2.isLocalization_stalk ⟨w, hw₁⟩
  set q := (U₁.2.primeIdealOf ⟨w, hw₁⟩).asIdeal with hqdef
  obtain ⟨L, hL⟩ : ∃ L : Γ(M₂, U₁.1) →+* M₂.presheaf.stalk w,
      L = algebraMap Γ(M₂, U₁.1) (M₂.presheaf.stalk w) := ⟨_, rfl⟩
  have hLg : ∀ r, L r = M₂.presheaf.germ U₁.1 w hw₁ r := fun r => by rw [hL]; rfl
  have hLu : ∀ r, r ∉ q → IsUnit (L r) := fun r hr => by
    rw [hL]; exact (IsLocalization.AtPrime.isUnit_to_map_iff (M₂.presheaf.stalk w) q r).mpr hr
  have hLu' : ∀ r, IsUnit (L r) → r ∉ q := fun r hr => by
    rw [hL] at hr; exact (IsLocalization.AtPrime.isUnit_to_map_iff (M₂.presheaf.stalk w) q r).mp hr

  have hIz : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) w = Ideal.span {L σ₁} := by
    rw [idealAt_eq_map_germ _ U₁ w hw₁, hZ₁, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) (hLg σ₁).symm
  obtain ⟨vs, hvs⟩ := pk_exists_unit_of_span_eq hs₀ (hs₀Z.symm.trans hIz)
  have hvsinv : L σ₁ = ↑vs⁻¹ * s₀ := by rw [hvs, ← mul_assoc, Units.inv_mul, one_mul]

  have hsurj : ∀ z : M₂.presheaf.stalk w, ∃ a' : Γ(M₂, U₁.1), ∃ b' : Γ(M₂, U₁.1), b' ∉ q ∧ z * L b' = L a' := by
    intro z
    obtain ⟨⟨a', b'⟩, h⟩ := IsLocalization.surj q.primeCompl z
    exact ⟨a', b', b'.2, by rw [hL]; exact h⟩
  choose num den hden hnd using hsurj
  have hnumu : ∀ z, IsUnit z → num z ∉ q := fun z hz => hLu' _ (by rw [← hnd]; exact hz.mul (hLu _ (hden z)))

  have hIXA : IX = (((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal U₁).map L := by
    rw [hL]; exact idealAt_eq_map_germ _ U₁ w hw₁
  set h : Fin (c + d) → Γ(M₂, U₁.1) := Fin.append (fun j => num (y j)) (fun k => num (t k)) with hhdef
  have hLh : (fun i => L (h i)) = Fin.append (fun j => y j * L (den (y j))) (fun k => t k * L (den (t k))) := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [hhdef, Fin.append_left, hnd]
    | right i => simp only [hhdef, Fin.append_right, hnd]
  have hIXh : IX = (Ideal.span (Set.range h)).map L := by
    rw [Ideal.map_span, ← Set.range_comp]
    change IX = Ideal.span (Set.range fun i => L (h i))
    rw [hLh, pk_range_append, Ideal.span_union, pk_span_range_mul_units _ _ (fun j => hLu _ (hden _)),
      pk_span_range_mul_units _ _ (fun k => hLu _ (hden _)), ← Ideal.span_union]
    exact hyt
  have hIXeq : (((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal U₁).map
      (algebraMap Γ(M₂, U₁.1) (M₂.presheaf.stalk w)) =
      (Ideal.span (Set.range h)).map (algebraMap Γ(M₂, U₁.1) (M₂.presheaf.stalk w)) := by
    rw [← hL, ← hIXA, hIXh]
  obtain ⟨tX, htXq, htX⟩ := pk_map_eq_of_isUnit q (M₂.presheaf.stalk w) _ _ (IsNoetherian.noetherian _)
    (Submodule.fg_span (Set.finite_range h)) hIXeq

  set pA : Ideal Γ(M₂, U₁.1) := P.comap L with hpAdef
  have hpAmap : pA.map L = P := by
    rw [hpAdef, hL]; exact IsLocalization.map_under q.primeCompl (M₂.presheaf.stalk w) P
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian pA : pA.FG)
  have hkA : ∀ g ∈ G, ∃ cg ∈ q.primeCompl, cg * (σ₁ ^ K * g) ∈ Ideal.span (Set.range h) := by
    intro g hg
    have hgP : L g ∈ P := by
      have : g ∈ pA := by rw [← hG]; exact Ideal.subset_span hg
      exact this
    have h1 : s₀ ^ K * L g ∈ IX := hsk (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hgP)
    have h2 : L (σ₁ ^ K * g) ∈ (Ideal.span (Set.range h)).map L := by
      rw [← hIXh, map_mul, map_pow, hvsinv, mul_pow, mul_assoc]
      exact Ideal.mul_mem_left _ _ h1
    rw [hL] at h2
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := q.primeCompl) (S := M₂.presheaf.stalk w)
      _ _).mp h2
  choose! cK hcKq hcK using hkA
  have hPIX : P * IX = (pA * Ideal.span (Set.range h)).map L := by
    rw [Ideal.map_mul, hpAmap, ← hIXh]
  have htA : ∀ k : Fin d, ∃ ck ∈ q.primeCompl, ck * (σ₁ ^ H * num (t k)) ∈ pA * Ideal.span (Set.range h) := by
    intro k
    have h1 : s₀ ^ H * t k ∈ P * IX := hst k
    have h2 : L (σ₁ ^ H * num (t k)) ∈ (pA * Ideal.span (Set.range h)).map L := by
      rw [← hPIX, map_mul, map_pow, hvsinv, ← hnd (t k), mul_pow]
      have : (↑vs⁻¹ ^ H * s₀ ^ H) * (t k * L (den (t k))) = (↑vs⁻¹ ^ H * L (den (t k))) * (s₀ ^ H * t k) := by
        ring
      rw [this]
      exact Ideal.mul_mem_left _ _ h1
    rw [hL] at h2
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := q.primeCompl) (S := M₂.presheaf.stalk w)
      _ _).mp h2
  choose cH hcHq hcH using htA

  set τ : Γ(M₂, U₁.1) := tX * (∏ g ∈ G, cK g) * ∏ k, cH k with hτdef
  have hτq : τ ∉ q := q.primeCompl.mul_mem (q.primeCompl.mul_mem htXq
    (q.primeCompl.prod_mem fun g hg => hcKq g hg)) (q.primeCompl.prod_mem fun k _ => hcHq k)
  set U : M₂.affineOpens := M₂.affineBasicOpen τ with hUdef
  have hwU : w ∈ U.1 := by
    show w ∈ M₂.basicOpen τ
    rw [Scheme.mem_basicOpen _ _ _ hw₁, ← hLg]
    exact hLu τ hτq
  set ρ : Γ(M₂, U₁.1) →+* Γ(M₂, U.1) := (M₂.presheaf.map (homOfLE (M₂.basicOpen_le τ)).op).hom with hρdef
  letI alg : Algebra Γ(M₂, U₁.1) Γ(M₂, U.1) := ρ.toAlgebra
  haveI hAway : IsLocalization.Away τ Γ(M₂, U.1) := U₁.2.isLocalization_basicOpen τ
  have hρτ : IsUnit (ρ τ) := IsLocalization.Away.algebraMap_isUnit τ
  have hρu : ∀ z, z ∣ τ → IsUnit (ρ z) := fun z hz => isUnit_of_dvd_unit (map_dvd ρ hz) hρτ
  have hgermρ : ∀ z, M₂.presheaf.germ U.1 w hwU (ρ z) = L z := fun z => by
    rw [hLg]; exact M₂.presheaf.germ_res_apply _ _ _ _

  set p : Ideal Γ(M₂, U.1) := P.comap (M₂.presheaf.germ U.1 w hwU).hom with hpdef
  have hmemp : ∀ z, z ∈ p ↔ M₂.presheaf.germ U.1 w hwU z ∈ P := fun z => Iff.rfl
  have hpcomap : p.comap ρ = pA := by
    ext z
    rw [Ideal.mem_comap, hmemp, hgermρ]
    rfl
  have hpmap : pA.map ρ = p := by
    rw [← hpcomap]; exact IsLocalization.map_under (Submonoid.powers τ) Γ(M₂, U.1) p
  have hpA_to_p : ∀ z ∈ pA, ρ z ∈ p := fun z hz => by rw [← hpmap]; exact Ideal.mem_map_of_mem ρ hz
  have hnotq : ∀ z, z ∉ q → ρ z ∉ (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal := by
    intro z hz
    rw [pk_primeIdealOf_eq U.2 w hwU, Ideal.mem_comap, hgermρ]
    exact fun hm => (IsLocalRing.mem_maximalIdeal _).mp hm (hLu z hz)

  set g : Fin (c + d + 1) → Γ(M₂, U.1) := Fin.snoc (fun i => ρ (h i)) ((ρ σ₁) ^ N) with hgdef
  have hcenter : dilatationCenter g (Fin.last (c + d)) = (Ideal.span (Set.range h)).map ρ := by
    rw [dilatationCenter, hgdef, pk_snoc_image, Ideal.map_span, ← Set.range_comp]
    rfl
  have hXU : ((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal U =
      (Ideal.span (Set.range h)).map ρ := by
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _ U₁ τ]
    exact htX _ ρ (hρu tX (Dvd.dvd.mul_right (dvd_mul_right _ _) _))
  have hZU : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal U = Ideal.span {ρ σ₁} := by
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _ U₁ τ, hZ₁, Ideal.map_span, Set.image_singleton]
    rfl
  have hPU : P = p.map (M₂.presheaf.germ U.1 w hwU).hom := by
    rw [← hpmap, Ideal.map_map]
    have : (M₂.presheaf.germ U.1 w hwU).hom.comp ρ = L := RingHom.ext hgermρ
    rw [this, hpAmap]
  have hpq : p ≤ (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal := by
    rw [pk_primeIdealOf_eq U.2 w hwU]
    intro z hz
    exact IsLocalRing.le_maximalIdeal hPp.ne_top hz
  have hsp : ρ σ₁ ∉ p := by
    rw [hmemp, hgermρ]
    intro hm
    apply hs₀P
    rw [hvs]
    exact Ideal.mul_mem_left _ _ hm
  have hgp : ∀ j, j ≠ Fin.last (c + d) → g j ∈ p := by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [hgdef, Fin.snoc_castSucc]
    apply hpA_to_p
    show L (h i) ∈ P
    have hm : L (h i) ∈ IX := by
      rw [hIXh]; exact Ideal.mem_map_of_mem L (Ideal.subset_span ⟨i, rfl⟩)
    exact hIXP hm
  have hG' : Ideal.span (G : Set Γ(M₂, U₁.1)) = pA := hG
  have hkU : ∀ r ∈ p, (ρ σ₁) ^ K * r ∈ dilatationCenter g (Fin.last (c + d)) := by
    intro r hr
    rw [hcenter]
    rw [← hpmap, ← hG', Ideal.map_span] at hr
    induction hr using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨gg, hgg, rfl⟩ := hz
      have h1 : ρ (cK gg * (σ₁ ^ K * gg)) ∈ (Ideal.span (Set.range h)).map ρ :=
        Ideal.mem_map_of_mem ρ (hcK gg hgg)
      rw [map_mul, map_mul, map_pow] at h1
      have hu' : IsUnit (ρ (cK gg)) :=
        hρu _ (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem cK hgg) tX) _)
      exact (Ideal.unit_mul_mem_iff_mem _ hu').mp h1
    | zero => simp
    | add z z' _ _ hz hz' => rw [mul_add]; exact add_mem hz hz'
    | smul a' z _ hz => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hz
  set Y : Finset (Fin (c + d + 1)) := Finset.univ.image (fun j : Fin c => Fin.castSucc (Fin.castAdd d j))
    with hYdef
  have hY : Fin.last (c + d) ∉ Y := by
    intro hm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    exact (Fin.castSucc_lt_last _).ne hj
  have htU : ∀ j, j ≠ Fin.last (c + d) → j ∉ Y →
      (ρ σ₁) ^ H * g j ∈ p * dilatationCenter g (Fin.last (c + d)) := by
    intro j hj hjY
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    induction i using Fin.addCases with
    | left i => exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hjY
    | right k =>
      rw [hcenter, ← hpmap, ← Ideal.map_mul, hgdef, Fin.snoc_castSucc]
      have h1 := Ideal.mem_map_of_mem ρ (hcH k)
      rw [map_mul, map_mul, map_pow] at h1
      have hu' : IsUnit (ρ (cH k)) := hρu _ (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem cH (Finset.mem_univ k)) _)
      have h2 := (Ideal.unit_mul_mem_iff_mem _ hu').mp h1
      have e' : h (Fin.natAdd c k) = num (t k) := Fin.append_right _ _ _
      rw [e']
      exact h2
  have hYcard : Y.card = c := by
    rw [Finset.card_image_of_injective _ (fun i i' hii => Fin.castAdd_injective _ _ (Fin.castSucc_injective _ hii)),
      Finset.card_univ, Fintype.card_fin]
  have hheight : (c : ℕ∞) ≤ p.height := by
    letI algU : Algebra Γ(M₂, U.1) (M₂.presheaf.stalk w) := M₂.presheaf.algebra_section_stalk ⟨w, hwU⟩
    haveI hlocU : IsLocalization.AtPrime (M₂.presheaf.stalk w) (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨w, hwU⟩
    haveI : IsLocalization.AtPrime (Localization.AtPrime P)
        (P.comap (algebraMap Γ(M₂, U.1) (M₂.presheaf.stalk w))) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl (Localization.AtPrime P) P
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height
      (P.comap (algebraMap Γ(M₂, U.1) (M₂.presheaf.stalk w))) (Localization.AtPrime P)
    have h2 := hreg.2
    rw [h1] at h2
    have h3 : (c : ℕ∞) = p.height := by exact_mod_cast h2
    exact h3.le

  have hxU : ∃ _ : IsLocalRing (M₂.presheaf.stalk w ⧸ P), IsRegularSystemOfParameters (M₂.presheaf.stalk w ⧸ P) e
      (fun j => Ideal.Quotient.mk P (M₂.presheaf.germ U.1 w hwU (ρ (num (x j))))) := by
    letI hQ : IsLocalRing (M₂.presheaf.stalk w ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
    refine ⟨hQ, ?_⟩
    have hfun : (fun j => Ideal.Quotient.mk P (M₂.presheaf.germ U.1 w hwU (ρ (num (x j))))) =
        fun j => Ideal.Quotient.mk P (x j) * ↑((hLu _ (hden (x j))).map (Ideal.Quotient.mk P)).unit := by
      funext j
      rw [hgermρ, ← hnd, map_mul, IsUnit.unit_spec]
    rw [hfun]
    exact snc_isRegularSystemOfParameters_mul_units _ hxr

  have huR : IsUnit u := pk_isUnit_of_isUnit_mk P hPp.ne_top hu
  set rs : M₂.presheaf.stalk w := ↑vs⁻¹ * u with hrsdef
  have hrsu : IsUnit rs := vs⁻¹.isUnit.mul huR
  have hsP : L σ₁ - rs * (∏ i, x i ^ a i) * (none : Option (Fin e)).elim 1 x ∈ P := by
    have h0 : s₀ - u * ∏ i, x i ^ a i ∈ P := Ideal.Quotient.eq.mp hsu
    have : L σ₁ - rs * (∏ i, x i ^ a i) * (none : Option (Fin e)).elim 1 x = ↑vs⁻¹ * (s₀ - u * ∏ i, x i ^ a i) := by
      rw [hvsinv, hrsdef]; simp only [Option.elim]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ h0
  have hsA := pk_clear L P x (fun i => num (x i)) (fun i => den (x i)) (fun i => hnd (x i)) a none rs
    (num rs) (den rs) (hnd rs) (L σ₁) σ₁ rfl hsP
  simp only [Option.elim, mul_one] at hsA

  choose! vE hvEu hvE using hv
  set εA : Fin n → Γ(M₂, U₁.1) := fun l => π.appLE UE.1 U₁.1 hU₁E (f l) with hεAdef
  have hεL : ∀ l, L (εA l) = (π.stalkMap w).hom (M.presheaf.germ UE.1 (π.base w) hwE (f l)) := fun l => by
    rw [hLg, pk_stalkMap_germ π UE.1 U₁.1 hU₁E w hw₁ hwE]
  have hεA : ∀ l ∈ S, L (den (vE l) * (∏ i, den (x i) ^ b l i) * (ι l).elim 1 (fun i => den (x i)) * εA l -
      num (vE l) * (∏ i, num (x i) ^ b l i) * (ι l).elim 1 (fun i => num (x i))) ∈ P := by
    intro l hl
    refine pk_clear L P x (fun i => num (x i)) (fun i => den (x i)) (fun i => hnd (x i)) (b l) (ι l) (vE l)
      (num (vE l)) (den (vE l)) (hnd _) _ (εA l) (hεL l) ?_
    exact Ideal.Quotient.eq.mp (hvE l hl)

  set S₁ := S.filter (fun l => (ι l).isSome = true) with hS₁
  set S₀ := S.filter (fun l => ¬ (ι l).isSome = true) with hS₀
  have he₁S : ∀ i, (S₁.equivFin.symm i).1 ∈ S := fun i => (Finset.mem_filter.mp (S₁.equivFin.symm i).2).1
  have he₁some : ∀ i, (ι (S₁.equivFin.symm i).1).isSome = true :=
    fun i => (Finset.mem_filter.mp (S₁.equivFin.symm i).2).2
  have he₀S : ∀ i, (S₀.equivFin.symm i).1 ∈ S := fun i => (Finset.mem_filter.mp (S₀.equivFin.symm i).2).1
  have he₀none : ∀ i, ι (S₀.equivFin.symm i).1 = none :=
    fun i => Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp (S₀.equivFin.symm i).2).2
  set ι' : Fin S₁.card → Fin e := fun i => (ι (S₁.equivFin.symm i).1).get (he₁some i) with hι'def
  have hι'eq : ∀ i, ι (S₁.equivFin.symm i).1 = some (ι' i) := fun i => (Option.some_get _).symm
  have hι'inj : Function.Injective ι' := by
    intro i i' hii
    have h1 : (S₁.equivFin.symm i).1 = (S₁.equivFin.symm i').1 :=
      hιi _ (he₁S i) _ (he₁S i') (ι' i) (hι'eq i) (by rw [hii]; exact hι'eq i')
    exact S₁.equivFin.symm.injective (Subtype.ext h1)

  have hUE : U.1 ≤ π ⁻¹ᵁ UE.1 := (M₂.basicOpen_le τ).trans hU₁E
  have hre : ∀ (T : Finset (Fin n)) (F : Fin n → Γ(M₂, U₁.1)),
      ∏ i : Fin T.card, F (T.equivFin.symm i).1 = ∏ l ∈ T, F l := fun T F => by
    rw [Equiv.prod_comp T.equivFin.symm (fun x : T => F x), Finset.prod_coe_sort]
  have hprodE : (∏ i, ρ (εA (S₁.equivFin.symm i).1)) * (∏ i, ρ (εA (S₀.equivFin.symm i).1)) =
      π.appLE UE.1 U.1 hUE (∏ l ∈ S, f l) := by
    rw [← map_prod ρ, ← map_prod ρ, ← map_mul, hre S₁ εA, hre S₀ εA, Finset.prod_filter_mul_prod_filter_not,
      hεAdef, ← map_prod, hρdef]
    exact pk_map_appLE π UE.1 U₁.1 U.1 hU₁E (M₂.basicOpen_le τ) _
  have hE' : ∀ (y : M₂) (hy : y ∈ U.1), π.base y ∈ (E : Set M) ↔
      (∏ i, ρ (εA (S₁.equivFin.symm i).1)) * (∏ i, ρ (εA (S₀.equivFin.symm i).1)) ∈
        (U.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro y hy
    have hπy : π.base y ∈ UE.1 := hUE hy
    have hpr : (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.comap (π.appLE UE.1 U.1 hUE).hom =
        (UE.2.primeIdealOf ⟨π.base y, hπy⟩).asIdeal :=
      congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE UE.1 UE.2 U.1 U.2 hUE hy)
    have h1 := Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf
      (Scheme.IdealSheafData.vanishingIdeal E) UE.2 hπy
    have h2 : π.base y ∈ (E : Set M) ↔ π.base y ∈ (Scheme.IdealSheafData.vanishingIdeal E).support := by
      rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rw [hprodE, ← Ideal.mem_comap, hpr, h2, h1]
    change (Scheme.IdealSheafData.vanishingIdeal E).ideal UE ≤ _ ↔ _
    rw [hEid, Ideal.span_singleton_le_iff_mem]
  have hprodq : ∀ k : Fin e → ℕ, (∏ j, den (x j) ^ k j) ∉ q := fun k =>
    q.primeCompl.prod_mem fun j _ => q.primeCompl.pow_mem (hden (x j)) _
  refine ⟨{
    U := U
    hw := hwU
    s := ρ σ₁
    hs := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers τ) Γ(M₂, U.1) hσ₁
    hZ := hZU
    m := c + d + 1
    g := g
    i₀ := Fin.last (c + d)
    hgs := by rw [hgdef, Fin.snoc_last]
    hX := hXU.trans hcenter.symm
    p := p
    hp := by show (P.comap _).IsPrime; infer_instance
    hP := hPU
    hpq := hpq
    hsp := hsp
    hg := hgp
    hk := hkU
    Y := Y
    hY := hY
    ht := htU
    hYp := by rw [hYcard]; exact hheight
    e := e
    x := fun j => ρ (num (x j))
    hPprime := hPp
    hx := hxU
    a := a
    u₀ := ρ (num rs)
    d₀ := ρ (den rs * ∏ i, den (x i) ^ a i)
    hu₀ := hnotq _ (hnumu _ hrsu)
    hd₀ := hnotq _ (q.primeCompl.mul_mem (hden rs) (hprodq a))
    hsx := by
      have := hpA_to_p _ hsA
      simpa only [map_sub, map_mul, map_prod, map_pow] using this
    r := S₁.card
    ε := fun i => ρ (εA (S₁.equivFin.symm i).1)
    b := fun i => b (S₁.equivFin.symm i).1
    ι := ι'
    hι := hι'inj
    hιa := fun i => hιa _ (he₁S i) (ι' i) (hι'eq i)
    hb := fun l i => by
      have := hb _ (he₁S l) i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    uε := fun i => ρ (num (vE (S₁.equivFin.symm i).1))
    dε := fun i => ρ (den (vE (S₁.equivFin.symm i).1) * (∏ j, den (x j) ^ b (S₁.equivFin.symm i).1 j) *
      den (x (ι' i)))
    huε := fun i => hnotq _ (hnumu _ (hvEu _ (he₁S i)))
    hdε := fun i => hnotq _ (q.primeCompl.mul_mem (q.primeCompl.mul_mem (hden _) (hprodq _)) (hden _))
    hε := fun i => by
      have h1 := hεA _ (he₁S i)
      rw [hι'eq i] at h1
      simp only [Option.elim] at h1
      have := hpA_to_p _ h1
      simpa only [map_sub, map_mul, map_prod, map_pow] using this
    r₀ := S₀.card
    ε₀ := fun i => ρ (εA (S₀.equivFin.symm i).1)
    b₀ := fun i => b (S₀.equivFin.symm i).1
    hb₀ := fun l i => by
      have := hb _ (he₀S l) i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    uε₀ := fun i => ρ (num (vE (S₀.equivFin.symm i).1))
    dε₀ := fun i => ρ (den (vE (S₀.equivFin.symm i).1) * ∏ j, den (x j) ^ b (S₀.equivFin.symm i).1 j)
    huε₀ := fun i => hnotq _ (hnumu _ (hvEu _ (he₀S i)))
    hdε₀ := fun i => hnotq _ (q.primeCompl.mul_mem (hden _) (hprodq _))
    hε₀ := fun i => by
      have h1 := hεA _ (he₀S i)
      rw [he₀none i] at h1
      simp only [Option.elim, mul_one] at h1
      have := hpA_to_p _ h1
      simpa only [map_sub, map_mul, map_prod, map_pow] using this
    hE := hE' }⟩

end Together.Embedded.ThirdBlowup
