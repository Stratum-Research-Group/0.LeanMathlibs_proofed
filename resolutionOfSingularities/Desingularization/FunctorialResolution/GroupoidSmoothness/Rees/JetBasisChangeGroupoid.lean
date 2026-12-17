import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
open Finset

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

namespace Rees

noncomputable section

section

variable {n : ℕ} {Λ : Type u} [CommRing Λ]

lemma sum_four_comm {M : Type u} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma sum_one_row_mul (f : Fin n → Λ) (s : Fin n) :
    ∑ l, (1 : Matrix (Fin n) (Fin n) Λ) s l * f l = f s := by
  simp [Matrix.one_apply]

lemma sum_one_col_mul (f : Fin n → Λ) (s : Fin n) :
    ∑ l, (1 : Matrix (Fin n) (Fin n) Λ) l s * f l = f s := by
  simp [Matrix.one_apply]

lemma sum_matrix_mul_apply_mul (M N : Matrix (Fin n) (Fin n) Λ) (f : Fin n → Λ) (s : Fin n) :
    ∑ l, (M * N) s l * f l = ∑ a, M s a * ∑ l, N a l * f l := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sum_mul_sum_comm (x y : Fin n → Λ) (F : Fin n → Fin n → Λ) :
    ∑ a, x a * ∑ p, y p * F p a = ∑ p, y p * ∑ a, x a * F p a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sum_mul_sum_sum_comm (x : Fin n → Λ) (y : Fin n → Fin n → Λ) (F : Fin n → Fin n → Fin n → Λ) :
    ∑ p, x p * ∑ a, ∑ b, y a b * F a b p = ∑ a, ∑ b, y a b * ∑ p, x p * F a b p := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sum_matrix_mul_sum_eq (A B : Matrix (Fin n) (Fin n) Λ) (W : Fin n → Λ) (i : Fin n) :
    ∑ p, A p i * ∑ a, B a p * W a = ∑ a, (B * A) a i * W a := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sum_sum_matrix_congr_mul_eq (A B : Matrix (Fin n) (Fin n) Λ) (W : Fin n → Fin n → Λ) (i j : Fin n) :
    ∑ p, ∑ q, A p i * A q j * ∑ a, ∑ b, B a p * B b q * W a b =
      ∑ a, ∑ b, (B * A) a i * (B * A) b j * W a b := by
  have : ∀ a b, (B * A) a i * (B * A) b j * W a b = ∑ p, ∑ q, A p i * A q j * (B a p * B b q * W a b) := by
    intro a b
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [this, Finset.mul_sum]
  exact sum_four_comm _

end

variable {R : Type u} [CommRing R] (J : JetPresentation R) {Λ : Type u} [CommRing Λ]

lemma inRange_of_deg_eq {i j a b : Fin J.rank} (ha : J.degree a = J.degree i) (hb : J.degree b = J.degree j)
    (h : J.DegreesInRange i j) : J.DegreesInRange a b := by
  unfold JetPresentation.DegreesInRange at *
  rw [ha, hb]
  exact h

def jetBasisChangeRefl (σ : R →+* Λ) : J.BasisChange Λ where
  source := σ
  target := σ
  matrix := 1
  matrix_unitCoeff := isUnit_one
  matrix_degree := by
    intro s l h
    by_contra hne
    exact h (Matrix.one_apply_ne (by rintro rfl; exact hne rfl))
  matrix_one := fun s => sum_one_row_mul _ s
  matrix_mul := by
    intro i j _ s
    rw [sum_one_row_mul]
    simp [Matrix.one_apply]
  matrix_levelMap := by
    intro i s
    rw [sum_one_row_mul]
    simp [Matrix.one_apply]

def jetBasisChangeScale (σ : R →+* Λ) (u : Λˣ) : J.BasisChange Λ where
  source := σ
  target := σ
  matrix := Matrix.diagonal fun i => (u : Λ) ^ ((J.degree i).1 + (J.degree i).2)
  matrix_unitCoeff := by
    refine Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)
    exact u.isUnit.pow _
  matrix_degree := by
    intro s l h
    by_contra hne
    exact h (Matrix.diagonal_apply_ne _ (by rintro rfl; exact hne rfl))
  matrix_one := by
    intro s
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : J.unitCoeff s = 0
    · simp [h]
    · rw [J.unitCoeff_degree s h]
      simp
  matrix_mul := by
    intro i j _ s
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : J.mulCoeff i j s = 0
    · simp [h]
    · have he : (J.degree s).1 + (J.degree s).2 = ((J.degree i).1 + (J.degree i).2) + ((J.degree j).1 + (J.degree j).2) := by
        rw [J.mulCoeff_degree i j s h, Prod.fst_add, Prod.snd_add]
        omega
      rw [he, pow_add]
  matrix_levelMap := by
    intro i s
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : J.levelMap i s = 0
    · simp [h]
    · obtain ⟨n, n', hi, hs⟩ := J.levelMap_degree i s h
      rw [hi, hs]
      congr 2
      simp only
      omega

def jetBasisChangeTrans (ε η : J.BasisChange Λ) (h : ε.target = η.source) : J.BasisChange Λ where
  source := ε.source
  target := η.target
  matrix := η.matrix * ε.matrix
  matrix_unitCoeff := η.matrix_unitCoeff.mul ε.matrix_unitCoeff
  matrix_degree := by
    intro s l hsl
    rw [Matrix.mul_apply] at hsl
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsl
    exact (η.matrix_degree s a (left_ne_zero_of_mul ha)).trans (ε.matrix_degree a l (right_ne_zero_of_mul ha))
  matrix_one := by
    intro s
    rw [sum_matrix_mul_apply_mul]
    simp only [ε.matrix_one, h]
    exact η.matrix_one s
  matrix_mul := by
    intro i j hij s
    have e2 : ∀ a b, ε.matrix a i * ε.matrix b j * ∑ p, η.matrix s p * η.source (J.mulCoeff a b p) =
        ε.matrix a i * ε.matrix b j * ∑ a', ∑ b', η.matrix a' a * η.matrix b' b * η.target (J.mulCoeff a' b' s) := by
      intro a b
      by_cases ha : ε.matrix a i = 0
      · simp [ha]
      by_cases hb : ε.matrix b j = 0
      · simp [hb]
      rw [η.matrix_mul a b (inRange_of_deg_eq J (ε.matrix_degree a i ha) (ε.matrix_degree b j hb) hij) s]
    calc ∑ l, (η.matrix * ε.matrix) s l * ε.source (J.mulCoeff i j l)
        = ∑ p, η.matrix s p * ∑ l, ε.matrix p l * ε.source (J.mulCoeff i j l) := sum_matrix_mul_apply_mul _ _ _ _
      _ = ∑ p, η.matrix s p * ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * η.source (J.mulCoeff a b p) := by
          simp only [ε.matrix_mul i j hij, h]
      _ = ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ∑ p, η.matrix s p * η.source (J.mulCoeff a b p) := sum_mul_sum_sum_comm _ _ _
      _ = ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ∑ a', ∑ b', η.matrix a' a * η.matrix b' b * η.target (J.mulCoeff a' b' s) := by
          simp only [e2]
      _ = ∑ a', ∑ b', (η.matrix * ε.matrix) a' i * (η.matrix * ε.matrix) b' j * η.target (J.mulCoeff a' b' s) := sum_sum_matrix_congr_mul_eq _ _ _ _ _
  matrix_levelMap := by
    intro i s
    calc ∑ l, (η.matrix * ε.matrix) s l * ε.source (J.levelMap i l)
        = ∑ a, η.matrix s a * ∑ l, ε.matrix a l * ε.source (J.levelMap i l) := sum_matrix_mul_apply_mul _ _ _ _
      _ = ∑ a, η.matrix s a * ∑ p, ε.matrix p i * η.source (J.levelMap p a) := by simp only [ε.matrix_levelMap i, h]
      _ = ∑ p, ε.matrix p i * ∑ a, η.matrix s a * η.source (J.levelMap p a) := sum_mul_sum_comm _ _ _
      _ = ∑ p, ε.matrix p i * ∑ b, η.matrix b p * η.target (J.levelMap b s) := by simp only [η.matrix_levelMap _ s]
      _ = ∑ b, (η.matrix * ε.matrix) b i * η.target (J.levelMap b s) := sum_matrix_mul_sum_eq _ _ _ _

lemma deg_eq_of_inverse_ne_zero (ε : J.BasisChange Λ) {Z : Matrix (Fin J.rank) (Fin J.rank) Λ} (hZ : Z * ε.matrix = 1) :
    ∀ s l, Z s l ≠ 0 → J.degree s = J.degree l := by
  have hGZ : ε.matrix * Z = 1 := mul_eq_one_comm.1 hZ
  intro s l hsl
  by_contra hne
  let P : Matrix (Fin J.rank) (Fin J.rank) Λ := Matrix.diagonal fun i => if J.degree i = J.degree l then 1 else 0
  have hGP : ε.matrix * P = P * ε.matrix := by
    ext a b
    simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : ε.matrix a b = 0
    · simp [hab]
    · rw [ε.matrix_degree a b hab]
      ring
  have hZP : Z * P = P * Z := by
    calc Z * P = Z * P * (ε.matrix * Z) := by rw [hGZ, Matrix.mul_one]
      _ = Z * (ε.matrix * P) * Z := by rw [hGP]; simp only [Matrix.mul_assoc]
      _ = P * Z := by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have := congrFun (congrFun hZP s) l
  simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul, if_neg hne, zero_mul] at this
  exact hsl (by simpa using this)

def jetBasisChangeSymm (ε : J.BasisChange Λ) (Z : Matrix (Fin J.rank) (Fin J.rank) Λ) (hZ : Z * ε.matrix = 1) : J.BasisChange Λ where
  source := ε.target
  target := ε.source
  matrix := Z
  matrix_unitCoeff := ⟨⟨Z, ε.matrix, hZ, mul_eq_one_comm.1 hZ⟩, rfl⟩
  matrix_degree := deg_eq_of_inverse_ne_zero J ε hZ
  matrix_one := by
    intro s
    calc ∑ l, Z s l * ε.target (J.unitCoeff l) = ∑ l, Z s l * ∑ m, ε.matrix l m * ε.source (J.unitCoeff m) := by
          simp only [ε.matrix_one]
      _ = ∑ m, (Z * ε.matrix) s m * ε.source (J.unitCoeff m) := (sum_matrix_mul_apply_mul _ _ _ _).symm
      _ = ε.source (J.unitCoeff s) := by rw [hZ, sum_one_row_mul]
  matrix_mul := by
    intro i j hij s
    have hGZ : ε.matrix * Z = 1 := mul_eq_one_comm.1 hZ
    have F : ∀ p q, J.DegreesInRange p q → ε.source (J.mulCoeff p q s) =
        ∑ a, ∑ b, ε.matrix a p * ε.matrix b q * ∑ t, Z s t * ε.target (J.mulCoeff a b t) := by
      intro p q hpq
      calc ε.source (J.mulCoeff p q s) = ∑ l, (Z * ε.matrix) s l * ε.source (J.mulCoeff p q l) := by rw [hZ, sum_one_row_mul]
        _ = ∑ t, Z s t * ∑ l, ε.matrix t l * ε.source (J.mulCoeff p q l) := sum_matrix_mul_apply_mul _ _ _ _
        _ = ∑ t, Z s t * ∑ a, ∑ b, ε.matrix a p * ε.matrix b q * ε.target (J.mulCoeff a b t) := by
            simp only [ε.matrix_mul p q hpq]
        _ = ∑ a, ∑ b, ε.matrix a p * ε.matrix b q * ∑ t, Z s t * ε.target (J.mulCoeff a b t) := sum_mul_sum_sum_comm _ _ _
    symm
    calc ∑ p, ∑ q, Z p i * Z q j * ε.source (J.mulCoeff p q s)
        = ∑ p, ∑ q, Z p i * Z q j * ∑ a, ∑ b, ε.matrix a p * ε.matrix b q * ∑ t, Z s t * ε.target (J.mulCoeff a b t) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases hp : Z p i = 0
          · simp [hp]
          by_cases hq : Z q j = 0
          · simp [hq]
          rw [F p q (inRange_of_deg_eq J (deg_eq_of_inverse_ne_zero J ε hZ p i hp) (deg_eq_of_inverse_ne_zero J ε hZ q j hq) hij)]
      _ = ∑ a, ∑ b, (ε.matrix * Z) a i * (ε.matrix * Z) b j * ∑ t, Z s t * ε.target (J.mulCoeff a b t) :=
          sum_sum_matrix_congr_mul_eq _ _ (fun a b => ∑ t, Z s t * ε.target (J.mulCoeff a b t)) _ _
      _ = ∑ l, Z s l * ε.target (J.mulCoeff i j l) := by
          rw [hGZ]
          simp [Matrix.one_apply]
  matrix_levelMap := by
    intro i s
    have hGZ : ε.matrix * Z = 1 := mul_eq_one_comm.1 hZ
    have F : ∀ p, ε.source (J.levelMap p s) = ∑ a, ε.matrix a p * ∑ t, Z s t * ε.target (J.levelMap a t) := by
      intro p
      calc ε.source (J.levelMap p s) = ∑ l, (Z * ε.matrix) s l * ε.source (J.levelMap p l) := by rw [hZ, sum_one_row_mul]
        _ = ∑ t, Z s t * ∑ l, ε.matrix t l * ε.source (J.levelMap p l) := sum_matrix_mul_apply_mul _ _ _ _
        _ = ∑ t, Z s t * ∑ a, ε.matrix a p * ε.target (J.levelMap a t) := by simp only [ε.matrix_levelMap p]
        _ = ∑ a, ε.matrix a p * ∑ t, Z s t * ε.target (J.levelMap a t) := sum_mul_sum_comm _ _ _
    symm
    calc ∑ p, Z p i * ε.source (J.levelMap p s)
        = ∑ p, Z p i * ∑ a, ε.matrix a p * ∑ t, Z s t * ε.target (J.levelMap a t) := by simp only [← F]
      _ = ∑ a, (ε.matrix * Z) a i * ∑ t, Z s t * ε.target (J.levelMap a t) :=
          sum_matrix_mul_sum_eq _ _ (fun a => ∑ t, Z s t * ε.target (J.levelMap a t)) _
      _ = ∑ l, Z s l * ε.target (J.levelMap i l) := by rw [hGZ, sum_one_col_mul]

end

theorem points_of_jetBasisChangeIdeal_iff : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PointsOfJetBasisChangeIdealIff.{u} := by
  intro k _ R _ _ J D _ x
  unfold IsPointOf JetPresentation.basisChangeIdeal
  constructor
  · intro hx
    have h0 : ∀ z ∈ J.basisChangeGenerators k, x z = 0 := fun z hz => (RingHom.mem_ker).1 (hx (Ideal.subset_span hz))
    refine ⟨⟨pointSource x, pointTarget x, pointMatrix x, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      have : (pointMatrix x).det = x (algebraMap _ (FrameGroupoidRing k R J.rank) (genericMatrixPolynomial k R J.rank).det) := by
        rw [RingHom.map_det, RingHom.map_det]
        rfl
      rw [this]
      exact (IsLocalization.Away.algebraMap_isUnit _).map x
    · intro s l hsl
      by_contra hne
      exact hsl (h0 _ (Or.inl ⟨s, l, hne, rfl⟩))
    · intro s
      have := h0 _ (Or.inr (Or.inl ⟨s, rfl⟩))
      simpa only [map_sub, map_sum, map_mul, sub_eq_zero, pointMatrix, pointSource, pointTarget, Matrix.map_apply,
        RingHom.comp_apply] using this
    · intro i j hij s
      have := h0 _ (Or.inr (Or.inr (Or.inl ⟨i, j, hij, s, rfl⟩)))
      simpa only [map_sub, map_sum, map_mul, sub_eq_zero, pointMatrix, pointSource, pointTarget, Matrix.map_apply,
        RingHom.comp_apply] using this
    · intro i s
      have := h0 _ (Or.inr (Or.inr (Or.inr ⟨i, s, rfl⟩)))
      simpa only [map_sub, map_sum, map_mul, sub_eq_zero, pointMatrix, pointSource, pointTarget, Matrix.map_apply,
        RingHom.comp_apply] using this
  · rintro ⟨ε, hσ, hσ₁, hg⟩
    have hm : ∀ s l, x (genericMatrix k R J.rank s l) = ε.matrix s l := fun s l => by rw [hg]; rfl
    have hs : ∀ a, x (sourceMap k R J.rank a) = ε.source a := fun a => by rw [hσ]; rfl
    have ht : ∀ a, x (targetMap k R J.rank a) = ε.target a := fun a => by rw [hσ₁]; rfl
    refine Ideal.span_le.2 ?_
    rintro z (⟨s, l, hne, rfl⟩ | ⟨s, rfl⟩ | ⟨i, j, hij, s, rfl⟩ | ⟨i, s, rfl⟩) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_mul, hm, hs, ht, sub_eq_zero]
    · by_contra h
      exact hne (ε.matrix_degree s l h)
    · exact ε.matrix_one s
    · exact ε.matrix_mul i j hij s
    · exact ε.matrix_levelMap i s

theorem jetBasisChangeIdeal_defines_groupoid : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeIdealDefinesGroupoid.{u} := by
  intro k _ R _ _ J
  have toPt : ∀ {D : Type u} [CommRing D] (x : FrameGroupoidRing k R J.rank →+* D) (ε : J.BasisChange D),
      ε.source = pointSource x → ε.target = pointTarget x → ε.matrix = pointMatrix x → IsPointOf (J.basisChangeIdeal k) x :=
    fun x ε h1 h2 h3 => (points_of_jetBasisChangeIdeal_iff k R J _ x).2 ⟨ε, h1, h2, h3⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro D _ x _ hst hm
    exact toPt x (jetBasisChangeRefl J (pointSource x)) rfl hst hm.symm
  · intro D _ x y z _ _ _ hxy hzs hzt hzm px py
    obtain ⟨ε, e1, e2, e3⟩ := (points_of_jetBasisChangeIdeal_iff k R J D x).1 px
    obtain ⟨η, f1, f2, f3⟩ := (points_of_jetBasisChangeIdeal_iff k R J D y).1 py
    exact toPt z (jetBasisChangeTrans J ε η (by rw [e2, f1, hxy])) (by show ε.source = pointSource z; rw [hzs, e1])
      (by show η.target = pointTarget z; rw [hzt, f2]) (by show η.matrix * ε.matrix = pointMatrix z; rw [hzm, e3, f3])
  · intro D _ x z _ _ hzs hzt hzm px
    obtain ⟨ε, e1, e2, e3⟩ := (points_of_jetBasisChangeIdeal_iff k R J D x).1 px
    exact toPt z (jetBasisChangeSymm J ε (pointMatrix z) (by rw [e3]; exact hzm)) (by show ε.target = pointSource z; rw [hzs, e2])
      (by show ε.source = pointTarget z; rw [hzt, e1]) rfl
  · intro D _ u x hst hm
    exact toPt x (jetBasisChangeScale J (pointSource x) u) rfl hst hm.symm

end Rees

end Desingularization.FunctorialResolution.GroupoidSmoothness
