/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace Set

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos838

/-- The number of convex subsets determined by a finite set $P$ of points of $\mathbb{R}^2$: the
subsets of $P$ that are in convex position (`ConvexIndep`). -/
noncomputable def numConvexSubsets (P : Finset ℝ²) : ℕ :=
  Set.ncard {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)}

/-- $f(n)$: the least number of convex subsets determined by $n$ points of $\mathbb{R}^2$ with no
three on a line. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
    numConvexSubsets P = m}

namespace Proof

/-! ### Coordinate helpers, slopes, and collinearity -/

private noncomputable def mkPt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma pt_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def slope (p q : ℝ²) : ℝ :=
  (q 1 - p 1) / (q 0 - p 0)

private def XDistinct (P : Finset ℝ²) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p 0 ≠ q 0

private lemma XDistinct.subset {P Q : Finset ℝ²} (hQP : Q ⊆ P) (hP : XDistinct P) :
    XDistinct Q :=
  fun p hp q hq hpq => hP p (hQP hp) q (hQP hq) hpq

private lemma nonTrilinear_subset {A B : Set ℝ²} (hAB : A ⊆ B) (hB : NonTrilinear B) :
    NonTrilinear A :=
  fun _ hx _ hy _ hz hxy hyz hxz => hB (hAB hx) (hAB hy) (hAB hz) hxy hyz hxz

private lemma det_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (b 0 - a 0) * (c 1 - a 1) = (c 0 - a 0) * (b 1 - a 1) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  have ha0 : a 0 = ra * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congr_fun (congr_arg WithLp.ofLp hra) 0
  have ha1 : a 1 = ra * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congr_fun (congr_arg WithLp.ofLp hra) 1
  have hb0 : b 0 = rb * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congr_fun (congr_arg WithLp.ofLp hrb) 0
  have hb1 : b 1 = rb * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congr_fun (congr_arg WithLp.ofLp hrb) 1
  have hc0 : c 0 = rc * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congr_fun (congr_arg WithLp.ofLp hrc) 0
  have hc1 : c 1 = rc * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congr_fun (congr_arg WithLp.ofLp hrc) 1
  rw [ha0, ha1, hb0, hb1, hc0, hc1]
  ring

private lemma collinear_of_det_zero {a b c : ℝ²} (hab : a 0 ≠ b 0)
    (hdet : (b 0 - a 0) * (c 1 - a 1) = (c 0 - a 0) * (b 1 - a 1)) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    apply pt_ext
    · have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
      change p 0 = (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
      field_simp [hne]
      ring
    · have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
      change p 1 = (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
      field_simp [hne]
      linarith

private lemma slope_ne_of_nonTrilinear {P : Set ℝ²} (hP : NonTrilinear P)
    {a b c : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    slope a b ≠ slope b c := by
  intro heq
  have h1 : b 0 - a 0 ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have h2 : c 0 - b 0 ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
  have hcross : (b 1 - a 1) * (c 0 - b 0) = (c 1 - b 1) * (b 0 - a 0) := by
    unfold slope at heq
    rwa [div_eq_div_iff h1 h2] at heq
  have hdet : (b 0 - a 0) * (c 1 - a 1) = (c 0 - a 0) * (b 1 - a 1) := by linarith
  have hcol := collinear_of_det_zero (ne_of_lt hab) hdet
  exact hP ha hb hc (fun h => hab.ne (congr_arg (fun p : ℝ² => p 0) h))
    (fun h => hbc.ne (congr_arg (fun p : ℝ² => p 0) h))
    (fun h => (hab.trans hbc).ne (congr_arg (fun p : ℝ² => p 0) h)) hcol

private lemma not_collinear_of_slope_ne {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hne : slope a b ≠ slope b c) : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hcol
  have hdet := det_zero_of_collinear hcol
  apply hne
  unfold slope
  have h1 : b 0 - a 0 ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have h2 : c 0 - b 0 ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
  rw [div_eq_div_iff h1 h2]
  linarith

/-! ### Shear equivalence to achieve pairwise distinct x-coordinates -/

private noncomputable def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p 0 + t * p 1) (p 1)
  invFun p := mkPt (p 0 - t * p 1) (p 1)
  map_add' p q := by
    apply pt_ext
    · simp; ring
    · simp
  map_smul' r p := by
    apply pt_ext
    · simp; ring
    · simp
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp

private lemma collinear_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) (s : Set ℝ²) :
    Collinear ℝ (e '' s) ↔ Collinear ℝ s := by
  constructor
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    obtain ⟨p₀, v, hv⟩ := h
    refine ⟨e.symm p₀, e.symm v, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := hv (e p) ⟨p, hp, rfl⟩
    refine ⟨r, ?_⟩
    have := congr_arg e.symm hr
    simpa [vadd_eq_add] using this
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    obtain ⟨p₀, v, hv⟩ := h
    refine ⟨e p₀, e v, fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨r, hr⟩ := hv p hp
    refine ⟨r, ?_⟩
    have := congr_arg e hr
    simpa [vadd_eq_add] using this

private lemma nonTrilinear_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {P : Set ℝ²}
    (hP : NonTrilinear P) : NonTrilinear (e '' P) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hab hbc hac hcol
  have himg : ({e a, e b, e c} : Set ℝ²) = e '' {a, b, c} := by ext x; simp
  rw [himg, collinear_image_linearEquiv] at hcol
  exact hP ha hb hc (fun h => hab (congr_arg e h))
    (fun h => hbc (congr_arg e h)) (fun h => hac (congr_arg e h)) hcol

private lemma convexIndep_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {S : Set ℝ²} :
    ConvexIndep (e '' S) ↔ ConvexIndep S := by
  constructor
  · intro h a ha hmem
    have h1 : e a ∈ (e.toLinearMap : ℝ² → ℝ²) '' convexHull ℝ (S \ {a}) := ⟨a, hmem, rfl⟩
    rw [LinearMap.image_convexHull (f := e.toLinearMap)] at h1
    have h2 : (e.toLinearMap : ℝ² → ℝ²) '' (S \ {a}) = (e '' S) \ {e a} := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyS, hya⟩, rfl⟩
        exact ⟨⟨y, hyS, rfl⟩, fun h => hya (e.injective h)⟩
      · rintro ⟨⟨y, hyS, rfl⟩, hya⟩
        exact ⟨y, ⟨hyS, fun h => hya (congr_arg e h)⟩, rfl⟩
    rw [h2] at h1
    exact h (e a) ⟨a, ha, rfl⟩ h1
  · intro h b hb hmem
    obtain ⟨a, ha, rfl⟩ := hb
    have h2 : (e '' S) \ {e a} = (e.toLinearMap : ℝ² → ℝ²) '' (S \ {a}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hyS, rfl⟩, hya⟩
        exact ⟨y, ⟨hyS, fun h => hya (congr_arg e h)⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, hya⟩, rfl⟩
        exact ⟨⟨y, hyS, rfl⟩, fun h => hya (e.injective h)⟩
    rw [h2, ← LinearMap.image_convexHull (f := e.toLinearMap)] at hmem
    obtain ⟨y, hy, hyEq⟩ := hmem
    exact h a ha (e.injective hyEq ▸ hy)

private lemma numConvexSubsets_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) (P : Finset ℝ²) :
    numConvexSubsets (P.image e) = numConvexSubsets P := by
  unfold numConvexSubsets
  have hinj : Function.Injective (fun S : Finset ℝ² => S.image e) := by
    intro S T hST
    dsimp only at hST
    ext x
    constructor <;> intro hx
    · have : e x ∈ T.image e := by rw [← hST]; exact Finset.mem_image_of_mem e hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact e.injective hyx ▸ hy
    · have : e x ∈ S.image e := by rw [hST]; exact Finset.mem_image_of_mem e hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact e.injective hyx ▸ hy
  have himg : {S : Finset ℝ² | S ⊆ P.image e ∧ ConvexIndep (S : Set ℝ²)} =
      (fun S : Finset ℝ² => S.image e) '' {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)} := by
    ext T
    constructor
    · rintro ⟨hTsub, hTconv⟩
      refine ⟨T.image e.symm, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hTsub hy)
        simpa using hz
      · rw [Finset.coe_image]
        exact (convexIndep_image_linearEquiv e.symm).mpr hTconv
      · ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨S, ⟨hSsub, hSconv⟩, rfl⟩
      refine ⟨Finset.image_subset_image hSsub, ?_⟩
      rw [Finset.coe_image]
      exact (convexIndep_image_linearEquiv e).mpr hSconv
  rw [himg, Set.ncard_image_of_injective _ hinj]

private lemma exists_shear_xDistinct (P : Finset ℝ²) :
    ∃ t : ℝ, XDistinct (P.image (shearEquiv t)) := by
  let bad : Finset ℝ := (P ×ˢ P).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
  have hab : a ≠ b := fun h => hpq (congr_arg (shearEquiv t) h)
  intro heq
  change a 0 + t * a 1 = b 0 + t * b 1 at heq
  by_cases h1 : a 1 = b 1
  · have h0 : a 0 = b 0 := by rw [h1] at heq; linarith
    exact hab (pt_ext h0 h1)
  · have hne : a 1 - b 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = -(a 0 - b 0) / (a 1 - b 1) := by
      field_simp [hne]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-! ### Cups and Caps -/

private def IsCup (L : List ℝ²) : Prop :=
  L.Pairwise (fun p q => p 0 < q 0) ∧
  ∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → slope L[i] L[j] < slope L[j] L[k]

private def IsCap (L : List ℝ²) : Prop :=
  L.Pairwise (fun p q => p 0 < q 0) ∧
  ∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → slope L[j] L[k] < slope L[i] L[j]

private lemma x_lt_of_pairwise {L : List ℝ²} (hL : L.Pairwise (fun p q => p 0 < q 0))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    L[i] 0 < L[j] 0 :=
  List.pairwise_iff_getElem.mp hL i j hi hj hij

private lemma nodup_of_x_pairwise {L : List ℝ²} (hL : L.Pairwise (fun p q => p 0 < q 0)) :
    L.Nodup :=
  hL.imp (fun h heq => h.ne (congr_arg (fun p : ℝ² => p 0) heq))

private lemma slope_between_lt {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : slope a b < slope b c) : slope a b < slope a c ∧ slope a c < slope b c := by
  have h1 : 0 < b 0 - a 0 := sub_pos.mpr hab
  have h2 : 0 < c 0 - b 0 := sub_pos.mpr hbc
  have h3 : 0 < c 0 - a 0 := sub_pos.mpr (hab.trans hbc)
  unfold slope at h ⊢
  rw [div_lt_div_iff₀ h1 h2] at h
  constructor
  · rw [div_lt_div_iff₀ h1 h3]; nlinarith
  · rw [div_lt_div_iff₀ h3 h2]; nlinarith

private lemma slope_between_gt {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : slope b c < slope a b) : slope b c < slope a c ∧ slope a c < slope a b := by
  have h1 : 0 < b 0 - a 0 := sub_pos.mpr hab
  have h2 : 0 < c 0 - b 0 := sub_pos.mpr hbc
  have h3 : 0 < c 0 - a 0 := sub_pos.mpr (hab.trans hbc)
  unfold slope at h ⊢
  rw [div_lt_div_iff₀ h2 h1] at h
  constructor
  · rw [div_lt_div_iff₀ h2 h3]; nlinarith
  · rw [div_lt_div_iff₀ h3 h1]; nlinarith

private lemma isCup_of_step {L : List ℝ²} (hx : L.Pairwise (fun p q => p 0 < q 0))
    (hstep : ∀ i (hi : i + 2 < L.length),
      slope L[i] L[i + 1] < slope L[i + 1] L[i + 2]) : IsCup L := by
  refine ⟨hx, ?_⟩
  -- First prove slope L[a] L[b] < slope L[b] L[b+1] for a < b < L.length - 1
  have hleft : ∀ d a (ha : a + d + 2 < L.length),
      slope L[a] L[a + d + 1] < slope L[a + d + 1] L[a + d + 2] := by
    intro d
    induction d with
    | zero => intro a ha; simpa using hstep a ha
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hstep (a + d + 1) (by omega)
      have hx1 := x_lt_of_pairwise hx (i := a) (j := a + d + 1) (by omega) (by omega) (by omega)
      have hx2 := x_lt_of_pairwise hx (i := a + d + 1) (j := a + d + 2) (by omega) (by omega) (by omega)
      have hmid := (slope_between_lt hx1 hx2 h1).2
      exact hmid.trans h2
  -- Next prove slope L[i] L[j] < slope L[j] L[k] by induction on k - j - 1
  intro i j k hi hj hk hij hjk
  obtain ⟨d1, rfl⟩ : ∃ d1, j = i + d1 + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, k = i + d1 + 1 + d2 + 1 := ⟨k - (i + d1 + 1) - 1, by omega⟩
  induction d2 with
  | zero => exact hleft d1 i (by omega)
  | succ d2 ih =>
    have h1 := ih (by omega) (by omega)
    have h2' : slope L[i + d1 + 1] L[i + d1 + 1 + d2 + 1] <
        slope L[i + d1 + 1 + d2 + 1] L[i + d1 + 1 + d2 + 2] := by
      exact hleft d2 (i + d1 + 1) (by omega)
    have hx1 := x_lt_of_pairwise hx (i := i + d1 + 1) (j := i + d1 + 1 + d2 + 1) (by omega) (by omega) (by omega)
    have hx2 := x_lt_of_pairwise hx (i := i + d1 + 1 + d2 + 1) (j := i + d1 + 1 + d2 + 2) (by omega) (by omega) (by omega)
    have hmid := (slope_between_lt hx1 hx2 h2').1
    exact h1.trans hmid

private lemma isCap_of_step {L : List ℝ²} (hx : L.Pairwise (fun p q => p 0 < q 0))
    (hstep : ∀ i (hi : i + 2 < L.length),
      slope L[i + 1] L[i + 2] < slope L[i] L[i + 1]) : IsCap L := by
  refine ⟨hx, ?_⟩
  have hleft : ∀ d a (ha : a + d + 2 < L.length),
      slope L[a + d + 1] L[a + d + 2] < slope L[a] L[a + d + 1] := by
    intro d
    induction d with
    | zero => intro a ha; simpa using hstep a ha
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hstep (a + d + 1) (by omega)
      have hx1 := x_lt_of_pairwise hx (i := a) (j := a + d + 1) (by omega) (by omega) (by omega)
      have hx2 := x_lt_of_pairwise hx (i := a + d + 1) (j := a + d + 2) (by omega) (by omega) (by omega)
      have hmid := (slope_between_gt hx1 hx2 h1).1
      exact h2.trans hmid
  intro i j k hi hj hk hij hjk
  obtain ⟨d1, rfl⟩ : ∃ d1, j = i + d1 + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, k = i + d1 + 1 + d2 + 1 := ⟨k - (i + d1 + 1) - 1, by omega⟩
  induction d2 with
  | zero => exact hleft d1 i (by omega)
  | succ d2 ih =>
    have h1 := ih (by omega) (by omega)
    have h2' : slope L[i + d1 + 1 + d2 + 1] L[i + d1 + 1 + d2 + 2] <
        slope L[i + d1 + 1] L[i + d1 + 1 + d2 + 1] :=
      hleft d2 (i + d1 + 1) (by omega)
    have hx1 := x_lt_of_pairwise hx (i := i + d1 + 1) (j := i + d1 + 1 + d2 + 1) (by omega) (by omega) (by omega)
    have hx2 := x_lt_of_pairwise hx (i := i + d1 + 1 + d2 + 1) (j := i + d1 + 1 + d2 + 2) (by omega) (by omega) (by omega)
    have hmid := (slope_between_gt hx1 hx2 h2').2
    exact hmid.trans h1

private lemma isCup_append_singleton {L : List ℝ²} {q : ℝ²} (hL : IsCup L)
    (hlen : 2 ≤ L.length)
    (hx : L[L.length - 1] 0 < q 0)
    (hslope : slope L[L.length - 2] L[L.length - 1] < slope L[L.length - 1] q) :
    IsCup (L ++ [q]) := by
  have hx' : (L ++ [q]).Pairwise (fun a b => a 0 < b 0) := by
    rw [List.pairwise_append]
    refine ⟨hL.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hlast : i = L.length - 1
    · subst hlast; exact hx
    · exact (x_lt_of_pairwise hL.1 hi (by omega) (by omega)).trans hx
  apply isCup_of_step hx'
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlast : i + 2 = L.length
  · have hi1 : i = L.length - 2 := by omega
    have hi2 : i + 1 = L.length - 1 := by omega
    simp only [List.getElem_append_left (show i < L.length by omega),
      List.getElem_append_left (show i + 1 < L.length by omega),
      List.getElem_append_right (show L.length ≤ i + 2 by omega)]
    have hzero : i + 2 - L.length = 0 := by omega
    simp only [hzero, List.getElem_singleton]
    convert hslope using 2
    · simp [hi1]
    · simp [hi2]
    · simp [hi2]
  · have hlt : i + 2 < L.length := by omega
    simp only [List.getElem_append_left (show i < L.length by omega),
      List.getElem_append_left (show i + 1 < L.length by omega),
      List.getElem_append_left hlt]
    exact hL.2 i (i + 1) (i + 2) (by omega) (by omega) hlt (by omega) (by omega)

private lemma isCap_cons {L : List ℝ²} {p : ℝ²} (hL : IsCap L)
    (hlen : 2 ≤ L.length)
    (hx : p 0 < L[0] 0)
    (hslope : slope L[0] L[1] < slope p L[0]) :
    IsCap (p :: L) := by
  have hx' : (p :: L).Pairwise (fun a b => a 0 < b 0) := by
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hL.1⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    by_cases hzero : i = 0
    · subst hzero; exact hx
    · exact hx.trans (x_lt_of_pairwise hL.1 (by omega) hi (by omega))
  apply isCap_of_step hx'
  intro i hi
  cases i with
  | zero => exact hslope
  | succ i =>
    simp only [List.length_cons] at hi
    exact hL.2 i (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma notMem_convexHull_of_linear_sep {S : Set ℝ²} {a : ℝ²}
    (φ : ℝ² →ₗ[ℝ] ℝ) (hsep : ∀ p ∈ S \ {a}, φ a < φ p) :
    a ∉ convexHull ℝ (S \ {a}) := by
  have hconv : Convex ℝ {p : ℝ² | φ a < φ p} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    have h1 : φ a = u * φ a + v * φ a := by rw [← add_mul, huv, one_mul]
    have h2 : u * φ a ≤ u * φ x := mul_le_mul_of_nonneg_left (le_of_lt hx) hu
    have h3 : v * φ a ≤ v * φ y := mul_le_mul_of_nonneg_left (le_of_lt hy) hv
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have : v = 1 := by linarith
      subst this; linarith
    · have : u * φ a < u * φ x := mul_lt_mul_of_pos_left hx hu'
      linarith
  have hsub : convexHull ℝ (S \ {a}) ⊆ {p : ℝ² | φ a < φ p} :=
    convexHull_min hsep hconv
  intro hmem
  exact lt_irrefl (φ a) (hsub hmem)

private lemma convexIndep_of_isCup {L : List ℝ²} (hL : IsCup L) :
    ConvexIndep (L.toFinset : Set ℝ²) := by
  intro a ha
  have haL : a ∈ L := List.mem_toFinset.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL
  by_cases hi0 : i = 0
  · subst hi0
    let φ : ℝ² →ₗ[ℝ] ℝ :=
      { toFun := fun p => p 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine notMem_convexHull_of_linear_sep φ fun p ⟨hpS, hpa⟩ => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hpS)
    have hj0 : 0 < j := by
      by_contra h
      have : j = 0 := by omega
      subst this; exact hpa rfl
    exact x_lt_of_pairwise hL.1 hi hj hj0
  · by_cases hil : i = L.length - 1
    · let φ : ℝ² →ₗ[ℝ] ℝ :=
        { toFun := fun p => -p 0
          map_add' := fun _ _ => by simp; ring
          map_smul' := fun _ _ => by simp }
      refine notMem_convexHull_of_linear_sep φ fun p ⟨hpS, hpa⟩ => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hpS)
      have hji : j < i := by
        by_contra h
        have : j = i := by omega
        subst this; exact hpa rfl
      change -L[i] 0 < -L[j] 0
      linarith [x_lt_of_pairwise hL.1 hj hi hji]
    · have hi_lt : i + 1 < L.length := by omega
      have hi_pos : 0 < i := by omega
      let mL := slope L[i - 1] L[i]
      let mR := slope L[i] L[i + 1]
      have hmLR : mL < mR :=
        hL.2 (i - 1) i (i + 1) (by omega) hi hi_lt (by omega) (by omega)
      let m := (mL + mR) / 2
      have hmL : mL < m := by dsimp only [m]; linarith
      have hmR : m < mR := by dsimp only [m]; linarith
      let φ : ℝ² →ₗ[ℝ] ℝ :=
        { toFun := fun p => p 1 - m * p 0
          map_add' := fun _ _ => by simp; ring
          map_smul' := fun _ _ => by simp; ring }
      refine notMem_convexHull_of_linear_sep φ fun p ⟨hpS, hpa⟩ => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hpS)
      have hne : j ≠ i := fun h => hpa (by subst h; rfl)
      change L[i] 1 - m * L[i] 0 < L[j] 1 - m * L[j] 0
      rcases lt_or_gt_of_ne hne with hji | hij
      · have hxj : L[j] 0 < L[i] 0 := x_lt_of_pairwise hL.1 hj hi hji
        have hsj : slope L[j] L[i] < m := by
          by_cases hjeq : j = i - 1
          · subst hjeq; exact hmL
          · have h1 := hL.2 j (i - 1) i hj (by omega) hi (by omega) (by omega)
            exact ((slope_between_lt (x_lt_of_pairwise hL.1 hj (by omega) (by omega))
              (x_lt_of_pairwise hL.1 (by omega) hi (by omega)) h1).2).trans hmL
        unfold slope at hsj
        have hpos : 0 < L[i] 0 - L[j] 0 := sub_pos.mpr hxj
        rw [div_lt_iff₀ hpos] at hsj
        linarith
      · have hxj : L[i] 0 < L[j] 0 := x_lt_of_pairwise hL.1 hi hj hij
        have hsj : m < slope L[i] L[j] := by
          by_cases hjeq : j = i + 1
          · subst hjeq; exact hmR
          · have h1 := hL.2 i (i + 1) j hi hi_lt hj (by omega) (by omega)
            exact hmR.trans (slope_between_lt (x_lt_of_pairwise hL.1 hi hi_lt (by omega))
              (x_lt_of_pairwise hL.1 hi_lt hj (by omega)) h1).1
        unfold slope at hsj
        have hpos : 0 < L[j] 0 - L[i] 0 := sub_pos.mpr hxj
        rw [lt_div_iff₀ hpos] at hsj
        linarith

private noncomputable def reflectYEquiv : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p 0) (-p 1)
  invFun p := mkPt (p 0) (-p 1)
  map_add' p q := by
    apply pt_ext
    · simp
    · simp; ring
  map_smul' r p := by apply pt_ext <;> simp
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp

private lemma slope_reflectY (p q : ℝ²) :
    slope (reflectYEquiv p) (reflectYEquiv q) = -slope p q := by
  unfold slope reflectYEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]
  ring

private lemma convexIndep_of_isCap {L : List ℝ²} (hL : IsCap L) :
    ConvexIndep (L.toFinset : Set ℝ²) := by
  have hcup : IsCup (L.map reflectYEquiv) := by
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_map]
      exact hL.1
    · intro i j k hi hj hk hij hjk
      simp only [List.length_map] at hi hj hk
      simp only [List.getElem_map, slope_reflectY, neg_lt_neg_iff]
      exact hL.2 i j k hi hj hk hij hjk
  have hconv := convexIndep_of_isCup hcup
  have hset : ((L.map reflectYEquiv).toFinset : Set ℝ²) = reflectYEquiv '' (L.toFinset : Set ℝ²) := by
    ext x
    simp
  rw [hset] at hconv
  exact (convexIndep_image_linearEquiv reflectYEquiv).mp hconv

/-! ### Erdős–Szekeres Cups–Caps Theorem -/

private theorem erdos_szekeres_cups_caps :
    ∀ s k l : ℕ, k + l = s → 2 ≤ k → 2 ≤ l →
      ∀ P : Finset ℝ², NonTrilinear (P : Set ℝ²) → XDistinct P →
        Nat.choose (k + l - 4) (k - 2) + 1 ≤ P.card →
        (∃ L : List ℝ², (∀ p ∈ L, p ∈ P) ∧ L.length = k ∧ IsCup L) ∨
        (∃ L : List ℝ², (∀ p ∈ L, p ∈ P) ∧ L.length = l ∧ IsCap L) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hkl hk hl P hP hX hcard
    by_cases hk2 : k = 2
    · subst hk2
      have hcard2 : 2 ≤ P.card := by
        have : Nat.choose (2 + l - 4) (2 - 2) = 1 := by simp
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
      have hxne : p 0 ≠ q 0 := hX p hp q hq hpq
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · left
        refine ⟨[p, q], fun x hx => ?_, rfl, ?_, fun i j k hi hj hk hij hjk => by simp at hk; omega⟩
        · simp at hx; rcases hx with rfl | rfl <;> assumption
        · simp [hlt]
      · left
        refine ⟨[q, p], fun x hx => ?_, rfl, ?_, fun i j k hi hj hk hij hjk => by simp at hk; omega⟩
        · simp at hx; rcases hx with rfl | rfl <;> assumption
        · simp [hgt]
    · by_cases hl2 : l = 2
      · subst hl2
        have hcard2 : 2 ≤ P.card := by
          have : Nat.choose (k + 2 - 4) (k - 2) = 1 := by
            have : k + 2 - 4 = k - 2 := by omega
            rw [this, Nat.choose_self]
          omega
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
        have hxne : p 0 ≠ q 0 := hX p hp q hq hpq
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · right
          refine ⟨[p, q], fun x hx => ?_, rfl, ?_, fun i j k hi hj hk hij hjk => by simp at hk; omega⟩
          · simp at hx; rcases hx with rfl | rfl <;> assumption
          · simp [hlt]
        · right
          refine ⟨[q, p], fun x hx => ?_, rfl, ?_, fun i j k hi hj hk hij hjk => by simp at hk; omega⟩
          · simp at hx; rcases hx with rfl | rfl <;> assumption
          · simp [hgt]
      · have hk3 : 3 ≤ k := by omega
        have hl3 : 3 ≤ l := by omega
        classical
        let L_end : Finset ℝ² := P.filter (fun p =>
          ∃ U : List ℝ², (∀ x ∈ U, x ∈ P) ∧ U.length = k - 1 ∧ IsCup U ∧
            U.getLast? = some p)
        let R : Finset ℝ² := P \ L_end
        have hchoose : Nat.choose (k + l - 4) (k - 2) =
            Nat.choose (k - 1 + l - 4) (k - 1 - 2) + Nat.choose (k + (l - 1) - 4) (k - 2) := by
          have h1 : k + l - 4 = (k + l - 5) + 1 := by omega
          have h2 : k - 2 = (k - 3) + 1 := by omega
          have h3 : k - 1 + l - 4 = k + l - 5 := by omega
          have h4 : k - 1 - 2 = k - 3 := by omega
          have h5 : k + (l - 1) - 4 = k + l - 5 := by omega
          rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ]
        have hLsub : L_end ⊆ P := Finset.filter_subset _ _
        have hRsub : R ⊆ P := Finset.sdiff_subset
        have hsum : R.card + L_end.card = P.card := Finset.card_sdiff_add_card_eq_card hLsub
        by_cases hRcard : Nat.choose (k - 1 + l - 4) (k - 1 - 2) + 1 ≤ R.card
        · have hres := ih (k - 1 + l) (by omega) (k - 1) l rfl (by omega) hl R
            (nonTrilinear_subset (Finset.coe_subset.mpr hRsub) hP) (hX.subset hRsub) hRcard
          rcases hres with ⟨U, hUP, hUlen, hUcup⟩ | ⟨C, hCP, hClen, hCcap⟩
          · exfalso
            have hne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen; omega
            obtain ⟨p, hp⟩ : ∃ p, U.getLast? = some p := by
              cases h : U.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
              | some p => exact ⟨p, rfl⟩
            have hpU : p ∈ U := List.mem_of_getLast? hp
            have hpR : p ∈ R := hUP p hpU
            have hpL : p ∈ L_end := Finset.mem_filter.mpr
              ⟨hRsub hpR, ⟨U, fun x hx => hRsub (hUP x hx), hUlen, hUcup, hp⟩⟩
            exact (Finset.mem_sdiff.mp hpR).2 hpL
          · exact Or.inr ⟨C, fun x hx => hRsub (hCP x hx), hClen, hCcap⟩
        · have hLcard : Nat.choose (k + (l - 1) - 4) (k - 2) + 1 ≤ L_end.card := by omega
          have hres := ih (k + (l - 1)) (by omega) k (l - 1) rfl hk (by omega) L_end
            (nonTrilinear_subset (Finset.coe_subset.mpr hLsub) hP) (hX.subset hLsub) hLcard
          rcases hres with ⟨U, hUL, hUlen, hUcup⟩ | ⟨C, hCL, hClen, hCcap⟩
          · exact Or.inl ⟨U, fun x hx => hLsub (hUL x hx), hUlen, hUcup⟩
          · have hC0_mem : C[0]'(by omega) ∈ L_end := hCL _ (List.getElem_mem _)
            obtain ⟨_, U, hUP, hUlen, hUcup, hUlast⟩ := Finset.mem_filter.mp hC0_mem
            have hUlast_eq : U[U.length - 1]'(by omega) = C[0]'(by omega) := by
              rw [List.getLast?_eq_getElem?] at hUlast
              rw [List.getElem?_eq_getElem (by omega)] at hUlast
              exact Option.some.inj hUlast
            let p := U[U.length - 2]'(by omega)
            let q := C[0]'(by omega)
            let r := C[1]'(by omega)
            have hpP : p ∈ P := hUP p (List.getElem_mem _)
            have hqP : q ∈ P := hLsub hC0_mem
            have hrP : r ∈ P := hLsub (hCL r (List.getElem_mem _))
            have hxpq : p 0 < q 0 := by
              dsimp only [p, q]
              rw [← hUlast_eq]
              exact x_lt_of_pairwise hUcup.1 (by omega) (by omega) (by omega)
            have hxqr : q 0 < r 0 := x_lt_of_pairwise hCcap.1 (by omega) (by omega) (by omega)
            have hsne : slope p q ≠ slope q r :=
              slope_ne_of_nonTrilinear hP hpP hqP hrP hxpq hxqr
            rcases lt_or_gt_of_ne hsne with hlt | hgt
            · left
              refine ⟨U ++ [r], fun x hx => ?_, by simp [hUlen]; omega, ?_⟩
              · rw [List.mem_append, List.mem_singleton] at hx
                rcases hx with hxU | rfl
                · exact hUP x hxU
                · exact hrP
              · exact isCup_append_singleton hUcup (by omega) (by rwa [hUlast_eq])
                  (by simpa only [hUlast_eq] using hlt)
            · right
              refine ⟨p :: C, fun x hx => ?_, by simp [hClen]; omega, ?_⟩
              · rw [List.mem_cons] at hx
                rcases hx with rfl | hxC
                · exact hpP
                · exact hLsub (hCL x hxC)
              · exact isCap_cons hCcap (by omega) hxpq hgt

private lemma exists_convexIndep_of_card {m : ℕ} (hm : 2 ≤ m) {P : Finset ℝ²}
    (hP : NonTrilinear (P : Set ℝ²)) (hcard : 4 ^ m ≤ P.card) :
    ∃ S : Finset ℝ², S ⊆ P ∧ S.card = m ∧ ConvexIndep (S : Set ℝ²) := by
  obtain ⟨t, hX⟩ := exists_shear_xDistinct P
  let e := shearEquiv t
  let Q := P.image e
  have hQcard : Q.card = P.card := Finset.card_image_of_injective P e.injective
  have hQnt : NonTrilinear (Q : Set ℝ²) := by
    rw [Finset.coe_image]
    exact nonTrilinear_image_linearEquiv e hP
  have hbound : Nat.choose (m + m - 4) (m - 2) + 1 ≤ Q.card := by
    have h1 : Nat.choose (m + m - 4) (m - 2) ≤ 2 ^ (m + m - 4) := Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (m + m - 4) + 1 ≤ 4 ^ m := by
      have h4 : 4 ^ m = 2 ^ (2 * m) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4]
      have hle : m + m - 4 + 2 ≤ 2 * m := by omega
      have hpow : 2 ^ (m + m - 4) * 4 ≤ 2 ^ (2 * m) := by
        calc 2 ^ (m + m - 4) * 4 = 2 ^ (m + m - 4 + 2) := by ring
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hle
      have hpos : 1 ≤ 2 ^ (m + m - 4) := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega
  have hres := erdos_szekeres_cups_caps (m + m) m m rfl hm hm Q hQnt hX hbound
  have hT : ∃ T : Finset ℝ², T ⊆ Q ∧ T.card = m ∧ ConvexIndep (T : Set ℝ²) := by
    rcases hres with ⟨L, hLQ, hLlen, hLcup⟩ | ⟨L, hLQ, hLlen, hLcap⟩
    · refine ⟨L.toFinset, fun x hx => hLQ x (List.mem_toFinset.mp hx), ?_,
        convexIndep_of_isCup hLcup⟩
      rw [List.toFinset_card_of_nodup (nodup_of_x_pairwise hLcup.1), hLlen]
    · refine ⟨L.toFinset, fun x hx => hLQ x (List.mem_toFinset.mp hx), ?_,
        convexIndep_of_isCap hLcap⟩
      rw [List.toFinset_card_of_nodup (nodup_of_x_pairwise hLcap.1), hLlen]
  obtain ⟨T, hTQ, hTcard, hTconv⟩ := hT
  refine ⟨T.image e.symm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hTQ hy)
    simpa using hz
  · rw [Finset.card_image_of_injective T e.symm.injective, hTcard]
  · rw [Finset.coe_image]
    exact (convexIndep_image_linearEquiv e.symm).mpr hTconv

/-! ### Double Counting Lower Bound -/

private lemma descFactorial_ineq {n M m : ℕ} (hMn : M ≤ n) :
    n ^ m * M.descFactorial m ≤ M ^ m * n.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : n * (M - m) ≤ M * (n - m) := by
      by_cases hm : m ≤ M
      · have hm' : m ≤ n := hm.trans hMn
        zify [hm, hm']
        nlinarith
      · have : M - m = 0 := by omega
        rw [this]; simp
    calc n ^ m * n * ((M - m) * M.descFactorial m)
        = (n * (M - m)) * (n ^ m * M.descFactorial m) := by ring
      _ ≤ (M * (n - m)) * (M ^ m * n.descFactorial m) :=
          Nat.mul_le_mul hstep ih
      _ = M ^ m * M * ((n - m) * n.descFactorial m) := by ring

private lemma numConvexSubsets_ge_trivial (P : Finset ℝ²) :
    P.card + 1 ≤ numConvexSubsets P := by
  classical
  let A : Finset (Finset ℝ²) := insert ∅ (P.image (fun p => ({p} : Finset ℝ²)))
  have hAcard : A.card = P.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Finset.singleton_injective]
    intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    exact Finset.singleton_ne_empty p hp
  have hAsub : (A : Set (Finset ℝ²)) ⊆ {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)} := by
    intro S hS
    simp only [Finset.mem_coe, A, Finset.mem_insert, Finset.mem_image] at hS
    rcases hS with rfl | ⟨p, hp, rfl⟩
    · refine ⟨Finset.empty_subset P, fun a ha => by simp at ha⟩
    · refine ⟨Finset.singleton_subset_iff.mpr hp, fun a ha => ?_⟩
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha
      subst ha
      simp
  have hfin : ({S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)}).Finite :=
    (P.powerset.finite_toSet).subset (fun S hS => Finset.mem_powerset.mpr hS.1)
  unfold numConvexSubsets
  rw [← hAcard, ← Set.ncard_coe_finset A]
  exact Set.ncard_le_ncard hAsub hfin

private lemma numConvexSubsets_sq_ge {n m : ℕ} (hm : 2 ≤ m)
    {P : Finset ℝ²} (hcard : P.card = n) (hP : NonTrilinear (P : Set ℝ²))
    (hM : (4 ^ m) ^ 2 ≤ n) :
    n ^ m ≤ (numConvexSubsets P) ^ 2 := by
  classical
  let M := 4 ^ m
  have hMle : M ≤ n := by
    have h1 : 4 ^ m ≤ (4 ^ m) ^ 2 := Nat.le_self_pow (by norm_num) (4 ^ m)
    dsimp only [M]
    omega
  have hmleM : m ≤ M := by
    calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  let Cm : Finset (Finset ℝ²) :=
    (P.powersetCard m).filter (fun S => ConvexIndep (S : Set ℝ²))
  have hCm_le : Cm.card ≤ numConvexSubsets P := by
    have hsub : (Cm : Set (Finset ℝ²)) ⊆ {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)} := by
      intro S hS
      simp only [Finset.mem_coe, Cm, Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact ⟨hS.1.1, hS.2⟩
    have hfin : ({S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)}).Finite :=
      (P.powerset.finite_toSet).subset (fun S hS => Finset.mem_powerset.mpr hS.1)
    unfold numConvexSubsets
    rw [← Set.ncard_coe_finset Cm]
    exact Set.ncard_le_ncard hsub hfin
  -- Double counting pairs (S, T) with S ∈ Cm, T ∈ P.powersetCard M, S ⊆ T
  let pairs := (Cm ×ˢ P.powersetCard M).filter (fun p => p.1 ⊆ p.2)
  have hlow : Nat.choose n M ≤ pairs.card := by
    have h1 : ∀ T ∈ P.powersetCard M,
        1 ≤ ((Cm.filter (fun S => S ⊆ T)).card) := by
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨S, hST, hScard, hSconv⟩ := exists_convexIndep_of_card hm
        (nonTrilinear_subset (Finset.coe_subset.mpr hT.1) hP) (by rw [hT.2])
      refine Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨?_, hST⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hST.trans hT.1, hScard⟩, hSconv⟩
    have hcard_pow : (P.powersetCard M).card = Nat.choose n M := by
      rw [Finset.card_powersetCard, hcard]
    calc Nat.choose n M = ∑ _T ∈ P.powersetCard M, 1 := by simp [hcard_pow]
      _ ≤ ∑ T ∈ P.powersetCard M, (Cm.filter (fun S => S ⊆ T)).card :=
          Finset.sum_le_sum h1
      _ = pairs.card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hhigh : pairs.card = Cm.card * Nat.choose (n - m) (M - m) := by
    have hfiber : ∀ S ∈ Cm,
        ((P.powersetCard M).filter (fun T => S ⊆ T)).card = Nat.choose (n - m) (M - m) := by
      intro S hS
      simp only [Cm, Finset.mem_filter, Finset.mem_powersetCard] at hS
      let f_map : Finset ℝ² → Finset ℝ² := fun U => S ∪ U
      have hbij : (P.powersetCard M).filter (fun T => S ⊆ T) =
          ((P \ S).powersetCard (M - m)).image f_map := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, f_map]
        constructor
        · rintro ⟨⟨hTP, hTcard⟩, hST⟩
          refine ⟨T \ S, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hST⟩
          · exact Finset.sdiff_subset_sdiff hTP Finset.Subset.rfl
          · rw [Finset.card_sdiff_of_subset hST, hTcard, hS.1.2]
        · rintro ⟨U, ⟨hUsub, hUcard⟩, rfl⟩
          have hdisj : Disjoint S U :=
            Finset.disjoint_left.mpr fun x hxS hxU => (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
          refine ⟨⟨Finset.union_subset hS.1.1 (hUsub.trans Finset.sdiff_subset), ?_⟩,
            Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj, hS.1.2, hUcard]
          omega
      rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset hS.1.1, hcard, hS.1.2]
      intro U₁ hU₁ U₂ hU₂ heq
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU₁ hU₂
      have hd1 : Disjoint S U₁ :=
        Finset.disjoint_left.mpr fun x hxS hxU => (Finset.mem_sdiff.mp (hU₁.1 hxU)).2 hxS
      have hd2 : Disjoint S U₂ :=
        Finset.disjoint_left.mpr fun x hxS hxU => (Finset.mem_sdiff.mp (hU₂.1 hxU)).2 hxS
      have h1 : (S ∪ U₁) \ S = U₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (S ∪ U₂) \ S = U₂ := Finset.union_sdiff_cancel_left hd2
      change S ∪ U₁ = S ∪ U₂ at heq
      rw [← h1, ← h2, heq]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    calc ∑ S ∈ Cm, ∑ T ∈ P.powersetCard M, (if S ⊆ T then 1 else 0)
        = ∑ S ∈ Cm, ((P.powersetCard M).filter (fun T => S ⊆ T)).card := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ _S ∈ Cm, Nat.choose (n - m) (M - m) := Finset.sum_congr rfl hfiber
      _ = Cm.card * Nat.choose (n - m) (M - m) := by simp
  have hCm_mul : Nat.choose n M ≤ Cm.card * Nat.choose (n - m) (M - m) := hhigh ▸ hlow
  -- Use C(n, M) * C(M, m) = C(n, m) * C(n - m, M - m)
  have hbinom : Nat.choose n m * Nat.choose (n - m) (M - m) = Nat.choose n M * Nat.choose M m := by
    have h := @Nat.choose_mul n M m hmleM
    linarith
  have hpos_nm : 0 < Nat.choose (n - m) (M - m) :=
    Nat.choose_pos (by omega)
  have hCm_choose : Nat.choose n m ≤ Cm.card * Nat.choose M m := by
    have hmul : Nat.choose n m * Nat.choose (n - m) (M - m) ≤
        (Cm.card * Nat.choose M m) * Nat.choose (n - m) (M - m) := by
      rw [hbinom]
      calc Nat.choose n M * Nat.choose M m
          ≤ (Cm.card * Nat.choose (n - m) (M - m)) * Nat.choose M m :=
            Nat.mul_le_mul_right _ hCm_mul
        _ = (Cm.card * Nat.choose M m) * Nat.choose (n - m) (M - m) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos_nm
  -- Convert to M^m * Cm.card ≥ n^m
  have hchoose_ineq : n ^ m * Nat.choose M m ≤ M ^ m * Nat.choose n m := by
    have hfact_pos : 0 < m.factorial := Nat.factorial_pos m
    have h1 := descFactorial_ineq (n := n) (M := M) (m := m) hMle
    have hdM : M.descFactorial m = Nat.choose M m * m.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hdn : n.descFactorial m = Nat.choose n m * m.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [hdM, hdn] at h1
    have h2 : (n ^ m * Nat.choose M m) * m.factorial ≤ (M ^ m * Nat.choose n m) * m.factorial := by
      linarith
    exact Nat.le_of_mul_le_mul_right h2 hfact_pos
  have hMm_pos : 0 < Nat.choose M m := Nat.choose_pos hmleM
  have hpow : n ^ m ≤ M ^ m * Cm.card := by
    have h1 : n ^ m * Nat.choose M m ≤ (M ^ m * Cm.card) * Nat.choose M m := by
      calc n ^ m * Nat.choose M m ≤ M ^ m * Nat.choose n m := hchoose_ineq
        _ ≤ M ^ m * (Cm.card * Nat.choose M m) := Nat.mul_le_mul_left _ hCm_choose
        _ = (M ^ m * Cm.card) * Nat.choose M m := by ring
    exact Nat.le_of_mul_le_mul_right h1 hMm_pos
  have hsq : n ^ (2 * m) ≤ M ^ (2 * m) * Cm.card ^ 2 := by
    have h1 := Nat.mul_le_mul hpow hpow
    calc n ^ (2 * m) = n ^ m * n ^ m := by rw [two_mul, pow_add]
      _ ≤ (M ^ m * Cm.card) * (M ^ m * Cm.card) := h1
      _ = M ^ (2 * m) * Cm.card ^ 2 := by rw [two_mul, pow_add]; ring
  have hM2m : M ^ (2 * m) ≤ n ^ m := by
    rw [show 2 * m = 2 * m from rfl, pow_mul]
    exact Nat.pow_le_pow_left hM m
  have hn_pos : 0 < n ^ m := Nat.pow_pos (by omega)
  have hfin_sq : n ^ m ≤ Cm.card ^ 2 := by
    have h1 : n ^ m * n ^ m ≤ n ^ m * Cm.card ^ 2 := by
      calc n ^ m * n ^ m = n ^ (2 * m) := by rw [two_mul, pow_add]
        _ ≤ M ^ (2 * m) * Cm.card ^ 2 := hsq
        _ ≤ n ^ m * Cm.card ^ 2 := Nat.mul_le_mul_right _ hM2m
    exact Nat.le_of_mul_le_mul_left h1 hn_pos
  exact hfin_sq.trans (Nat.pow_le_pow_left hCm_le 2)

/-! ### Upper Bound Construction (Recursive Point Sets `P_m`) -/

private lemma convexIndep_split_cup_cap {S : Finset ℝ²} (hS : ConvexIndep (S : Set ℝ²))
    (hnt : NonTrilinear (S : Set ℝ²)) (hX : XDistinct S) (hcard : 2 ≤ S.card) :
    ∃ (U D : List ℝ²),
      (∀ p ∈ U, p ∈ S) ∧ (∀ p ∈ D, p ∈ S) ∧
      IsCap U ∧ IsCup D ∧
      S.card + 2 ≤ U.length + D.length := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pL, hpL, hpL_min⟩ := S.exists_min_image (fun p => p 0) hne
  obtain ⟨pR, hpR, hpR_max⟩ := S.exists_max_image (fun p => p 0) hne
  have hpLR : pL ≠ pR := by
    intro heq
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) pL
    have h1 : pL 0 ≤ q 0 := hpL_min q hq
    have h2 : q 0 ≤ pL 0 := heq ▸ hpR_max q hq
    exact hX q hq pL hpL hqp (le_antisymm h2 h1)
  have hxLR : pL 0 < pR 0 := lt_of_le_of_ne (hpL_min pR hpR) (hX pL hpL pR hpR hpLR)
  let m0 := slope pL pR
  let Uset : Finset ℝ² := S.filter (fun p => p = pL ∨ p = pR ∨ m0 < slope pL p)
  let Dset : Finset ℝ² := S.filter (fun p => p = pL ∨ p = pR ∨ slope pL p < m0)
  have hUsub : Uset ⊆ S := Finset.filter_subset _ _
  have hDsub : Dset ⊆ S := Finset.filter_subset _ _
  have hUnion : Uset ∪ Dset = S := by
    ext p
    simp only [Finset.mem_union, Uset, Dset, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h1 : p = pL
      · exact Or.inl ⟨hp, Or.inl h1⟩
      by_cases h2 : p = pR
      · exact Or.inl ⟨hp, Or.inr (Or.inl h2)⟩
      have hxpL : pL 0 < p 0 := lt_of_le_of_ne (hpL_min p hp) (hX pL hpL p hp (Ne.symm h1))
      have hxpR : p 0 < pR 0 := lt_of_le_of_ne (hpR_max p hp) (hX p hp pR hpR h2)
      have hsne : slope pL p ≠ m0 := by
        intro heq
        have hpos1 : 0 < p 0 - pL 0 := sub_pos.mpr hxpL
        have hpos2 : 0 < pR 0 - pL 0 := sub_pos.mpr hxLR
        unfold m0 slope at heq
        rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2)] at heq
        have hcol := collinear_of_det_zero (ne_of_lt hxpL) (by linarith)
        exact hnt hpL hp hpR (Ne.symm h1) h2 hpLR hcol
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · exact Or.inr ⟨hp, Or.inr (Or.inr hlt)⟩
      · exact Or.inl ⟨hp, Or.inr (Or.inr hgt)⟩
  have hInter : ({pL, pR} : Finset ℝ²) ⊆ Uset ∩ Dset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hpL, Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨hpL, Or.inl rfl⟩⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hpR, Or.inr (Or.inl rfl)⟩,
        Finset.mem_filter.mpr ⟨hpR, Or.inr (Or.inl rfl)⟩⟩
  have hcard_sum : S.card + 2 ≤ Uset.card + Dset.card := by
    have h1 := Finset.card_union_add_card_inter Uset Dset
    rw [hUnion] at h1
    have h2 : 2 ≤ (Uset ∩ Dset).card :=
      calc 2 = ({pL, pR} : Finset ℝ²).card := (Finset.card_pair hpLR).symm
        _ ≤ (Uset ∩ Dset).card := Finset.card_le_card hInter
    omega
  -- Sort Uset and Dset by lexicographic order on (p 0, p 1)
  let lexLE : ℝ² → ℝ² → Prop := fun a b => a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 ≤ b 1)
  have : Std.Total lexLE := ⟨fun a b => by
    rcases lt_trichotomy (a 0) (b 0) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (a 1) (b 1) with h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
    · exact Or.inr (Or.inl h)⟩
  have : IsTrans ℝ² lexLE := ⟨fun a b c hab hbc => by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩⟩
  have : Std.Antisymm lexLE := ⟨fun a b hab hba => by
    apply pt_ext
    · rcases hab with h1 | ⟨h1, _⟩ <;> rcases hba with h2 | ⟨h2, _⟩
      · linarith
      · linarith
      · linarith
      · exact h1
    · rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
      · linarith
      · linarith
      · linarith
      · exact le_antisymm h1' h2'⟩
  let U : List ℝ² := Uset.sort lexLE
  let D : List ℝ² := Dset.sort lexLE
  have hU_mem : ∀ p, p ∈ U ↔ p ∈ Uset := fun p => Finset.mem_sort _
  have hD_mem : ∀ p, p ∈ D ↔ p ∈ Dset := fun p => Finset.mem_sort _
  have hU_len : U.length = Uset.card := Finset.length_sort _
  have hD_len : D.length = Dset.card := Finset.length_sort _
  have hU_pw : U.Pairwise (fun a b => a 0 < b 0) := by
    have hle := Uset.pairwise_sort lexLE
    have hnd := Uset.sort_nodup lexLE
    exact (hle.and hnd).imp_of_mem fun {a b} ha hb ⟨hab, hne⟩ => by
      have hxne := hX a (hUsub ((hU_mem a).mp ha)) b (hUsub ((hU_mem b).mp hb)) hne
      rcases hab with hlt | ⟨heq, _⟩
      · exact hlt
      · exact absurd heq hxne
  have hD_pw : D.Pairwise (fun a b => a 0 < b 0) := by
    have hle := Dset.pairwise_sort lexLE
    have hnd := Dset.sort_nodup lexLE
    exact (hle.and hnd).imp_of_mem fun {a b} ha hb ⟨hab, hne⟩ => by
      have hxne := hX a (hDsub ((hD_mem a).mp ha)) b (hDsub ((hD_mem b).mp hb)) hne
      rcases hab with hlt | ⟨heq, _⟩
      · exact hlt
      · exact absurd heq hxne
  -- Helper: if b lies vertically between segment [p1, p2] and segment [q1, q2] with p1,p2,q1,q2 ∈ S \ {b}, contradiction!
  have h_no_sandwich : ∀ a b c : ℝ², a ∈ S → b ∈ S → c ∈ S →
      a 0 < b 0 → b 0 < c 0 → b ≠ pL → b ≠ pR →
      ¬ ((slope a b < slope b c ∧ m0 < slope pL b) ∨
         (slope b c < slope a b ∧ slope pL b < m0)) := by
    intro a b c ha hb hc hab hbc hbL hbR hcase
    have ha_ne : a ≠ b := fun h => hab.ne (congr_arg (fun p : ℝ² => p 0) h)
    have hc_ne : c ≠ b := fun h => hbc.ne (congr_arg (fun p : ℝ² => p 0) h).symm
    have hxpL : pL 0 < b 0 := lt_of_le_of_ne (hpL_min b hb) (hX pL hpL b hb hbL.symm)
    have hxpR : b 0 < pR 0 := lt_of_le_of_ne (hpR_max b hb) (hX b hb pR hpR hbR)
    -- Point on segment [a, c] at x = b 0
    let t1 : ℝ := (b 0 - a 0) / (c 0 - a 0)
    have ht1_pos : 0 < t1 := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
    have ht1_lt : t1 < 1 := (div_lt_one (sub_pos.mpr (hab.trans hbc))).mpr (by linarith)
    let q1 : ℝ² := (1 - t1) • a + t1 • c
    have hq1_mem : q1 ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) := by
      have ha' : a ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) :=
        subset_convexHull ℝ _ ⟨ha, ha_ne⟩
      have hc' : c ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) :=
        subset_convexHull ℝ _ ⟨hc, hc_ne⟩
      exact (convex_convexHull ℝ _) ha' hc' (by linarith) (le_of_lt ht1_pos) (by ring)
    have hq1_0 : q1 0 = b 0 := by
      change (1 - t1) * a 0 + t1 * c 0 = b 0
      dsimp only [t1]
      have hne0 : c 0 - a 0 ≠ 0 := ne_of_gt (sub_pos.mpr (hab.trans hbc))
      field_simp [hne0]; ring
    -- Point on segment [pL, pR] at x = b 0
    let t2 : ℝ := (b 0 - pL 0) / (pR 0 - pL 0)
    have ht2_pos : 0 < t2 := div_pos (sub_pos.mpr hxpL) (sub_pos.mpr hxLR)
    have ht2_lt : t2 < 1 := (div_lt_one (sub_pos.mpr hxLR)).mpr (by linarith)
    let q2 : ℝ² := (1 - t2) • pL + t2 • pR
    have hq2_mem : q2 ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) := by
      have hL' : pL ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) :=
        subset_convexHull ℝ _ ⟨hpL, hbL.symm⟩
      have hR' : pR ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) :=
        subset_convexHull ℝ _ ⟨hpR, hbR.symm⟩
      exact (convex_convexHull ℝ _) hL' hR' (by linarith) (le_of_lt ht2_pos) (by ring)
    have hq2_0 : q2 0 = b 0 := by
      change (1 - t2) * pL 0 + t2 * pR 0 = b 0
      dsimp only [t2]
      have hne0 : pR 0 - pL 0 ≠ 0 := ne_of_gt (sub_pos.mpr hxLR)
      field_simp [hne0]; ring
    have hbetween : (q2 1 < b 1 ∧ b 1 < q1 1) ∨ (q1 1 < b 1 ∧ b 1 < q2 1) := by
      rcases hcase with ⟨hsl, hm⟩ | ⟨hsl, hm⟩
      · left
        constructor
        · change (1 - t2) * pL 1 + t2 * pR 1 < b 1
          dsimp only [t2]
          unfold m0 slope at hm
          have hpos1 : 0 < b 0 - pL 0 := sub_pos.mpr hxpL
          have hpos2 : 0 < pR 0 - pL 0 := sub_pos.mpr hxLR
          rw [div_lt_div_iff₀ hpos2 hpos1] at hm
          rw [sub_mul, one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
          have : pL 1 - (b 0 - pL 0) * pL 1 / (pR 0 - pL 0) + (b 0 - pL 0) * pR 1 / (pR 0 - pL 0) =
              pL 1 + (b 0 - pL 0) * (pR 1 - pL 1) / (pR 0 - pL 0) := by
            field_simp [ne_of_gt hpos2]; ring
          rw [this]
          have : (b 0 - pL 0) * (pR 1 - pL 1) / (pR 0 - pL 0) < b 1 - pL 1 := by
            rw [div_lt_iff₀ hpos2]; linarith
          linarith
        · change b 1 < (1 - t1) * a 1 + t1 * c 1
          dsimp only [t1]
          have hsac := (slope_between_lt hab hbc hsl).1
          unfold slope at hsac
          have hpos1 : 0 < b 0 - a 0 := sub_pos.mpr hab
          have hpos2 : 0 < c 0 - a 0 := sub_pos.mpr (hab.trans hbc)
          rw [div_lt_div_iff₀ hpos1 hpos2] at hsac
          have : (1 - (b 0 - a 0) / (c 0 - a 0)) * a 1 + (b 0 - a 0) / (c 0 - a 0) * c 1 =
              a 1 + (b 0 - a 0) * (c 1 - a 1) / (c 0 - a 0) := by
            field_simp [ne_of_gt hpos2]; ring
          rw [this]
          have : b 1 - a 1 < (b 0 - a 0) * (c 1 - a 1) / (c 0 - a 0) := by
            rw [lt_div_iff₀ hpos2]; linarith
          linarith
      · right
        constructor
        · change (1 - t1) * a 1 + t1 * c 1 < b 1
          dsimp only [t1]
          have hsac := (slope_between_gt hab hbc hsl).2
          unfold slope at hsac
          have hpos1 : 0 < b 0 - a 0 := sub_pos.mpr hab
          have hpos2 : 0 < c 0 - a 0 := sub_pos.mpr (hab.trans hbc)
          rw [div_lt_div_iff₀ hpos2 hpos1] at hsac
          have : (1 - (b 0 - a 0) / (c 0 - a 0)) * a 1 + (b 0 - a 0) / (c 0 - a 0) * c 1 =
              a 1 + (b 0 - a 0) * (c 1 - a 1) / (c 0 - a 0) := by
            field_simp [ne_of_gt hpos2]; ring
          rw [this]
          have : (b 0 - a 0) * (c 1 - a 1) / (c 0 - a 0) < b 1 - a 1 := by
            rw [div_lt_iff₀ hpos2]; linarith
          linarith
        · change b 1 < (1 - t2) * pL 1 + t2 * pR 1
          dsimp only [t2]
          unfold m0 slope at hm
          have hpos1 : 0 < b 0 - pL 0 := sub_pos.mpr hxpL
          have hpos2 : 0 < pR 0 - pL 0 := sub_pos.mpr hxLR
          rw [div_lt_div_iff₀ hpos1 hpos2] at hm
          have : (1 - (b 0 - pL 0) / (pR 0 - pL 0)) * pL 1 + (b 0 - pL 0) / (pR 0 - pL 0) * pR 1 =
              pL 1 + (b 0 - pL 0) * (pR 1 - pL 1) / (pR 0 - pL 0) := by
            field_simp [ne_of_gt hpos2]; ring
          rw [this]
          have : b 1 - pL 1 < (b 0 - pL 0) * (pR 1 - pL 1) / (pR 0 - pL 0) := by
            rw [lt_div_iff₀ hpos2]; linarith
          linarith
    have hb_in : b ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) := by
      rcases hbetween with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · let s : ℝ := (b 1 - q2 1) / (q1 1 - q2 1)
        have hs0 : 0 ≤ s := le_of_lt (div_pos (sub_pos.mpr hlo) (sub_pos.mpr (hlo.trans hhi)))
        have hs1 : 0 ≤ 1 - s := by
          have : s < 1 := (div_lt_one (sub_pos.mpr (hlo.trans hhi))).mpr (by linarith)
          linarith
        have hb_eq : b = (1 - s) • q2 + s • q1 := by
          apply pt_ext
          · change b 0 = (1 - s) * q2 0 + s * q1 0
            rw [hq2_0, hq1_0]; ring
          · change b 1 = (1 - s) * q2 1 + s * q1 1
            dsimp only [s]
            have hne1 : q1 1 - q2 1 ≠ 0 := ne_of_gt (sub_pos.mpr (hlo.trans hhi))
            field_simp [hne1]; ring
        exact hb_eq.symm ▸ (convex_convexHull ℝ _) hq2_mem hq1_mem hs1 hs0 (by ring)
      · let s : ℝ := (b 1 - q1 1) / (q2 1 - q1 1)
        have hs0 : 0 ≤ s := le_of_lt (div_pos (sub_pos.mpr hlo) (sub_pos.mpr (hlo.trans hhi)))
        have hs1 : 0 ≤ 1 - s := by
          have : s < 1 := (div_lt_one (sub_pos.mpr (hlo.trans hhi))).mpr (by linarith)
          linarith
        have hb_eq : b = (1 - s) • q1 + s • q2 := by
          apply pt_ext
          · change b 0 = (1 - s) * q1 0 + s * q2 0
            rw [hq1_0, hq2_0]; ring
          · change b 1 = (1 - s) * q1 1 + s * q2 1
            dsimp only [s]
            have hne1 : q2 1 - q1 1 ≠ 0 := ne_of_gt (sub_pos.mpr (hlo.trans hhi))
            field_simp [hne1]; ring
        exact hb_eq.symm ▸ (convex_convexHull ℝ _) hq1_mem hq2_mem hs1 hs0 (by ring)
    exact hS b hb hb_in
  have hU_cap : IsCap U := by
    refine ⟨hU_pw, fun i j k hi hj hk hij hjk => ?_⟩
    have haU : U[i] ∈ Uset := (hU_mem _).mp (List.getElem_mem _)
    have hbU : U[j] ∈ Uset := (hU_mem _).mp (List.getElem_mem _)
    have hcU : U[k] ∈ Uset := (hU_mem _).mp (List.getElem_mem _)
    have haS : U[i] ∈ S := hUsub haU
    have hbS : U[j] ∈ S := hUsub hbU
    have hcS : U[k] ∈ S := hUsub hcU
    have hab : U[i] 0 < U[j] 0 := x_lt_of_pairwise hU_pw hi hj hij
    have hbc : U[j] 0 < U[k] 0 := x_lt_of_pairwise hU_pw hj hk hjk
    have hbL : U[j] ≠ pL := fun h => not_lt_of_ge (hpL_min U[i] haS) (h ▸ hab)
    have hbR : U[j] ≠ pR := fun h => not_lt_of_ge (hpR_max U[k] hcS) (h ▸ hbc)
    have hbm : m0 < slope pL U[j] := by
      rcases (Finset.mem_filter.mp hbU).2 with h | h | h
      · exact absurd h hbL
      · exact absurd h hbR
      · exact h
    have hsne := slope_ne_of_nonTrilinear hnt haS hbS hcS hab hbc
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · exact absurd (Or.inl ⟨hlt, hbm⟩) (h_no_sandwich U[i] U[j] U[k] haS hbS hcS hab hbc hbL hbR)
    · exact hgt
  have hD_cup : IsCup D := by
    refine ⟨hD_pw, fun i j k hi hj hk hij hjk => ?_⟩
    have haD : D[i] ∈ Dset := (hD_mem _).mp (List.getElem_mem _)
    have hbD : D[j] ∈ Dset := (hD_mem _).mp (List.getElem_mem _)
    have hcD : D[k] ∈ Dset := (hD_mem _).mp (List.getElem_mem _)
    have haS : D[i] ∈ S := hDsub haD
    have hbS : D[j] ∈ S := hDsub hbD
    have hcS : D[k] ∈ S := hDsub hcD
    have hab : D[i] 0 < D[j] 0 := x_lt_of_pairwise hD_pw hi hj hij
    have hbc : D[j] 0 < D[k] 0 := x_lt_of_pairwise hD_pw hj hk hjk
    have hbL : D[j] ≠ pL := fun h => not_lt_of_ge (hpL_min D[i] haS) (h ▸ hab)
    have hbR : D[j] ≠ pR := fun h => not_lt_of_ge (hpR_max D[k] hcS) (h ▸ hbc)
    have hbm : slope pL D[j] < m0 := by
      rcases (Finset.mem_filter.mp hbD).2 with h | h | h
      · exact absurd h hbL
      · exact absurd h hbR
      · exact h
    have hsne := slope_ne_of_nonTrilinear hnt haS hbS hcS hab hbc
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · exact hlt
    · exact absurd (Or.inr ⟨hgt, hbm⟩) (h_no_sandwich D[i] D[j] D[k] haS hbS hcS hab hbc hbL hbR)
  exact ⟨U, D, fun p hp => hUsub ((hU_mem p).mp hp), fun p hp => hDsub ((hD_mem p).mp hp),
    hU_cap, hD_cup, by omega⟩

private noncomputable def scaleYEquiv (ε : ℝ) (hε : ε ≠ 0) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p 0) (ε * p 1)
  invFun p := mkPt (p 0) (ε⁻¹ * p 1)
  map_add' p q := by
    apply pt_ext
    · simp
    · simp; ring
  map_smul' r p := by
    apply pt_ext
    · simp
    · simp; ring
  left_inv p := by apply pt_ext <;> simp [hε]
  right_inv p := by apply pt_ext <;> simp [hε]

private lemma list_length_filter_add_not {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : p a <;> simp [h] <;> omega

private lemma isCup_sublist {L' L : List ℝ²} (hsub : L'.Sublist L) (hcup : IsCup L) :
    IsCup L' := by
  have hx : L'.Pairwise (fun p q => p 0 < q 0) := hcup.1.sublist hsub
  refine ⟨hx, fun i j k hi hj hk hij hjk => ?_⟩
  have hmem_i : L'[i] ∈ L := hsub.subset (List.getElem_mem hi)
  have hmem_j : L'[j] ∈ L := hsub.subset (List.getElem_mem hj)
  have hmem_k : L'[k] ∈ L := hsub.subset (List.getElem_mem hk)
  obtain ⟨i', hi', hEq_i⟩ := List.mem_iff_getElem.mp hmem_i
  obtain ⟨j', hj', hEq_j⟩ := List.mem_iff_getElem.mp hmem_j
  obtain ⟨k', hk', hEq_k⟩ := List.mem_iff_getElem.mp hmem_k
  have hxij : L[i'] 0 < L[j'] 0 := by
    rw [hEq_i, hEq_j]; exact x_lt_of_pairwise hx hi hj hij
  have hxjk : L[j'] 0 < L[k'] 0 := by
    rw [hEq_j, hEq_k]; exact x_lt_of_pairwise hx hj hk hjk
  have hi'j' : i' < j' := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
    · exact lt_irrefl _ hxij
    · exact lt_asymm hxij (x_lt_of_pairwise hcup.1 hj' hi' hlt)
  have hj'k' : j' < k' := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
    · exact lt_irrefl _ hxjk
    · exact lt_asymm hxjk (x_lt_of_pairwise hcup.1 hk' hj' hlt)
  rw [← hEq_i, ← hEq_j, ← hEq_k]
  exact hcup.2 i' j' k' hi' hj' hk' hi'j' hj'k'

private lemma isCap_sublist {L' L : List ℝ²} (hsub : L'.Sublist L) (hcap : IsCap L) :
    IsCap L' := by
  have hx : L'.Pairwise (fun p q => p 0 < q 0) := hcap.1.sublist hsub
  refine ⟨hx, fun i j k hi hj hk hij hjk => ?_⟩
  have hmem_i : L'[i] ∈ L := hsub.subset (List.getElem_mem hi)
  have hmem_j : L'[j] ∈ L := hsub.subset (List.getElem_mem hj)
  have hmem_k : L'[k] ∈ L := hsub.subset (List.getElem_mem hk)
  obtain ⟨i', hi', hEq_i⟩ := List.mem_iff_getElem.mp hmem_i
  obtain ⟨j', hj', hEq_j⟩ := List.mem_iff_getElem.mp hmem_j
  obtain ⟨k', hk', hEq_k⟩ := List.mem_iff_getElem.mp hmem_k
  have hxij : L[i'] 0 < L[j'] 0 := by
    rw [hEq_i, hEq_j]; exact x_lt_of_pairwise hx hi hj hij
  have hxjk : L[j'] 0 < L[k'] 0 := by
    rw [hEq_j, hEq_k]; exact x_lt_of_pairwise hx hj hk hjk
  have hi'j' : i' < j' := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
    · exact lt_irrefl _ hxij
    · exact lt_asymm hxij (x_lt_of_pairwise hcap.1 hj' hi' hlt)
  have hj'k' : j' < k' := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
    · exact lt_irrefl _ hxjk
    · exact lt_asymm hxjk (x_lt_of_pairwise hcap.1 hk' hj' hlt)
  rw [← hEq_i, ← hEq_j, ← hEq_k]
  exact hcap.2 i' j' k' hi' hj' hk' hi'j' hj'k'

private lemma exists_erdos_szekeres_set (m : ℕ) :
    ∃ P : Finset ℝ², P.card = 2 ^ m ∧ NonTrilinear (P : Set ℝ²) ∧ XDistinct P ∧
      (∀ L : List ℝ², (∀ p ∈ L, p ∈ P) → IsCup L → L.length ≤ m + 1) ∧
      (∀ L : List ℝ², (∀ p ∈ L, p ∈ P) → IsCap L → L.length ≤ m + 1) := by
  classical
  induction m with
  | zero =>
    refine ⟨{mkPt 0 0}, by simp, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb c hc hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · intro L hLP hcup
      have hnd := nodup_of_x_pairwise hcup.1
      have hle : L.toFinset.card ≤ ({mkPt 0 0} : Finset ℝ²).card :=
        Finset.card_le_card (fun x hx => hLP x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hnd, Finset.card_singleton] at hle
      exact hle
    · intro L hLP hcap
      have hnd := nodup_of_x_pairwise hcap.1
      have hle : L.toFinset.card ≤ ({mkPt 0 0} : Finset ℝ²).card :=
        Finset.card_le_card (fun x hx => hLP x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hnd, Finset.card_singleton] at hle
      exact hle
  | succ m ih =>
    obtain ⟨P, hPcard, hPnt, hPX, hPcup, hPcap⟩ := ih
    -- Bound coordinates and slopes of P
    let Mx : ℝ := 1 + ∑ p ∈ P, |p 0|
    let My : ℝ := 1 + ∑ p ∈ P, |p 1|
    let Ms : ℝ := 1 + ∑ pq ∈ P ×ˢ P, |slope pq.1 pq.2|
    have hMx_pos : 0 < Mx := by
      have : 0 ≤ ∑ p ∈ P, |p 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMy_pos : 0 < My := by
      have : 0 ≤ ∑ p ∈ P, |p 1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMs_pos : 0 < Ms := by
      have : 0 ≤ ∑ pq ∈ P ×ˢ P, |slope pq.1 pq.2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hPx_le : ∀ p ∈ P, |p 0| ≤ Mx := fun p hp => by
      have h1 : |p 0| ≤ ∑ q ∈ P, |q 0| := Finset.single_le_sum (fun q _ => abs_nonneg (q 0)) hp
      linarith
    have hPy_le : ∀ p ∈ P, |p 1| ≤ My := fun p hp => by
      have h1 : |p 1| ≤ ∑ q ∈ P, |q 1| := Finset.single_le_sum (fun q _ => abs_nonneg (q 1)) hp
      linarith
    have hPs_le : ∀ p ∈ P, ∀ q ∈ P, |slope p q| ≤ Ms := fun p hp q hq => by
      have h1 : |slope p q| ≤ ∑ pq ∈ P ×ˢ P, |slope pq.1 pq.2| :=
        Finset.single_le_sum (f := fun pq : ℝ² × ℝ² => |slope pq.1 pq.2|) (a := (p, q))
          (fun pq _ => abs_nonneg (slope pq.1 pq.2))
          (Finset.mem_product.mpr ⟨hp, hq⟩)
      linarith
    let ε : ℝ := 1 / (8 * Ms)
    have hε_pos : 0 < ε := by positivity
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    let T : ℝ := 10 * (Mx + ε * My + 1)
    have hT_pos : 0 < T := by positivity
    let fA : ℝ² → ℝ² := fun p => mkPt (p 0) (ε * p 1)
    let fB : ℝ² → ℝ² := fun p => mkPt (p 0 + T) (T + ε * p 1)
    have hfA_inj : Function.Injective fA := (scaleYEquiv ε hε_ne).injective
    have hfB_inj : Function.Injective fB := by
      intro p q h
      have h0 := congr_arg (fun r : ℝ² => r 0) h
      have h1 := congr_arg (fun r : ℝ² => r 1) h
      simp only [fB, mkPt_zero, mkPt_one] at h0 h1
      apply pt_ext
      · linarith
      · exact mul_left_cancel₀ hε_ne (by linarith)
    let A : Finset ℝ² := P.image fA
    let B : Finset ℝ² := P.image fB
    -- Cross x-ordering and slopes
    have hAB_x : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0 := by
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      have hp0 := (abs_le.mp (hPx_le p hp)).2
      have hq0 := (abs_le.mp (hPx_le q hq)).1
      simp only [fA, fB, mkPt_zero]
      nlinarith
    have hA_slope : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → |slope a1 a2| < 1 / 4 := by
      intro a1 ha1 a2 ha2 hne
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp ha2
      have hs : slope (fA p1) (fA p2) = ε * slope p1 p2 := by
        unfold slope fA; simp only [mkPt_zero, mkPt_one]; ring
      rw [hs, abs_mul, abs_of_pos hε_pos]
      have hle := hPs_le p1 hp1 p2 hp2
      have : ε * Ms = 1 / 8 := by dsimp only [ε]; field_simp [ne_of_gt hMs_pos]
      nlinarith
    have hB_slope : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → |slope b1 b2| < 1 / 4 := by
      intro b1 hb1 b2 hb2 hne
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hb1
      obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hb2
      have hs : slope (fB p1) (fB p2) = ε * slope p1 p2 := by
        unfold slope fB; simp only [mkPt_zero, mkPt_one]; ring
      rw [hs, abs_mul, abs_of_pos hε_pos]
      have hle := hPs_le p1 hp1 p2 hp2
      have : ε * Ms = 1 / 8 := by dsimp only [ε]; field_simp [ne_of_gt hMs_pos]
      nlinarith
    have hAB_slope : ∀ a ∈ A, ∀ b ∈ B, (1 : ℝ) / 2 < slope a b := by
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      have hp0 := abs_le.mp (hPx_le p hp)
      have hq0 := abs_le.mp (hPx_le q hq)
      have hp1 := abs_le.mp (hPy_le p hp)
      have hq1 := abs_le.mp (hPy_le q hq)
      unfold slope fA fB
      simp only [mkPt_zero, mkPt_one]
      have hden : 0 < q 0 + T - p 0 := by nlinarith
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
      nlinarith
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
      lt_irrefl (x 0) (hAB_x x hxA x hxB)
    -- NonTrilinear for A and B separately
    have hAnt : NonTrilinear (A : Set ℝ²) := by
      have hAeq : (A : Set ℝ²) = (scaleYEquiv ε hε_ne) '' (P : Set ℝ²) := by
        ext x; simp [A, fA, scaleYEquiv]
      rw [hAeq]
      exact nonTrilinear_image_linearEquiv (scaleYEquiv ε hε_ne) hPnt
    have hBnt : NonTrilinear (B : Set ℝ²) := by
      rintro x hx y hy z hz hxy hyz hxz hcol
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      have hdet := det_zero_of_collinear hcol
      simp only [fB, mkPt_zero, mkPt_one] at hdet
      have hdetP : (q 0 - p 0) * (r 1 - p 1) = (r 0 - p 0) * (q 1 - p 1) := by
        have h1 : ε * ((q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hε_ne
        · linarith
      have hpq : p ≠ q := fun h => hxy (congr_arg fB h)
      have hqr : q ≠ r := fun h => hyz (congr_arg fB h)
      have hpr : p ≠ r := fun h => hxz (congr_arg fB h)
      exact hPnt hp hq hr hpq hqr hpr (collinear_of_det_zero (hPX p hp q hq hpq) hdetP)
    refine ⟨A ∪ B, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfA_inj,
        Finset.card_image_of_injective _ hfB_inj, hPcard]
      ring
    · -- NonTrilinear (A ∪ B)
      intro x hx y hy z hz hxy hyz hxz hcol
      have hx' : x ∈ A ∪ B := hx
      have hy' : y ∈ A ∪ B := hy
      have hz' : z ∈ A ∪ B := hz
      -- Helper for sorted triple a 0 < b 0 < c 0
      have hsorted : ∀ a b c : ℝ², a ∈ A ∪ B → b ∈ A ∪ B → c ∈ A ∪ B →
          a 0 < b 0 → b 0 < c 0 → ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
        intro a b c ha hb hc hab hbc
        rcases Finset.mem_union.mp ha with haA | haB <;>
        rcases Finset.mem_union.mp hb with hbA | hbB <;>
        rcases Finset.mem_union.mp hc with hcA | hcB
        · exact hAnt haA hbA hcA (fun h => hab.ne (congr_arg (fun p : ℝ² => p 0) h))
            (fun h => hbc.ne (congr_arg (fun p : ℝ² => p 0) h))
            (fun h => (hab.trans hbc).ne (congr_arg (fun p : ℝ² => p 0) h))
        · apply not_collinear_of_slope_ne hab hbc
          have h1 := (abs_lt.mp (hA_slope a haA b hbA (fun h => hab.ne (congr_arg (fun p : ℝ² => p 0) h)))).2
          have h2 := hAB_slope b hbA c hcB
          linarith
        · exact absurd (hAB_x c hcA b hbB) (not_lt.mpr (le_of_lt hbc))
        · apply not_collinear_of_slope_ne hab hbc
          have h1 := hAB_slope a haA b hbB
          have h2 := (abs_lt.mp (hB_slope b hbB c hcB (fun h => hbc.ne (congr_arg (fun p : ℝ² => p 0) h)))).2
          linarith
        · exact absurd (hAB_x b hbA a haB) (not_lt.mpr (le_of_lt hab))
        · exact absurd (hAB_x b hbA a haB) (not_lt.mpr (le_of_lt hab))
        · exact absurd (hAB_x c hcA b hbB) (not_lt.mpr (le_of_lt hbc))
        · exact hBnt haB hbB hcB (fun h => hab.ne (congr_arg (fun p : ℝ² => p 0) h))
            (fun h => hbc.ne (congr_arg (fun p : ℝ² => p 0) h))
            (fun h => (hab.trans hbc).ne (congr_arg (fun p : ℝ² => p 0) h))
      -- Sort x, y, z by x-coordinate
      have hXAB : XDistinct (A ∪ B) := by
        intro p hp q hq hpq
        rcases Finset.mem_union.mp hp with hpA | hpB <;>
        rcases Finset.mem_union.mp hq with hqA | hqB
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpA
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqA
          exact hPX u hu v hv (fun h => hpq (congr_arg fA h))
        · exact ne_of_lt (hAB_x p hpA q hqB)
        · exact ne_of_gt (hAB_x q hqA p hpB)
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpB
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqB
          have hne := hPX u hu v hv (fun h => hpq (congr_arg fB h))
          simp only [fB, mkPt_zero]
          intro h; exact hne (by linarith)
      have hxy0 := hXAB x hx' y hy' hxy
      have hyz0 := hXAB y hy' z hz' hyz
      have hxz0 := hXAB x hx' z hz' hxz
      rcases lt_or_gt_of_ne hxy0 with h1 | h1 <;>
      rcases lt_or_gt_of_ne hyz0 with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxz0 with h3 | h3
      · exact hsorted x y z hx' hy' hz' h1 h2 hcol
      · linarith
      · exact hsorted x z y hx' hz' hy' h3 h2 (by rwa [Set.pair_comm y z] at hcol)
      · exact hsorted z x y hz' hx' hy' h3 h1 (by
          have : ({x, y, z} : Set ℝ²) = {z, x, y} := by ext w; simp; tauto
          rwa [this] at hcol)
      · exact hsorted y x z hy' hx' hz' h1 h3 (by
          have : ({x, y, z} : Set ℝ²) = {y, x, z} := by ext w; simp; tauto
          rwa [this] at hcol)
      · exact hsorted y z x hy' hz' hx' h2 h3 (by
          have : ({x, y, z} : Set ℝ²) = {y, z, x} := by ext w; simp; tauto
          rwa [this] at hcol)
      · linarith
      · exact hsorted z y x hz' hy' hx' h2 h1 (by
          have : ({x, y, z} : Set ℝ²) = {z, y, x} := by ext w; simp; tauto
          rwa [this] at hcol)
    · -- XDistinct (A ∪ B)
      intro p hp q hq hpq
      rcases Finset.mem_union.mp hp with hpA | hpB <;>
      rcases Finset.mem_union.mp hq with hqA | hqB
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpA
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqA
        exact hPX u hu v hv (fun h => hpq (congr_arg fA h))
      · exact ne_of_lt (hAB_x p hpA q hqB)
      · exact ne_of_gt (hAB_x q hqA p hpB)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpB
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqB
        have hne := hPX u hu v hv (fun h => hpq (congr_arg fB h))
        simp only [fB, mkPt_zero]
        intro h; exact hne (by linarith)
    · -- Max cup length ≤ m + 2
      intro L hLAB hcup
      let LA := L.filter (fun p => decide (p ∈ A))
      let LB := L.filter (fun p => decide (p ∈ B))
      have hlen_eq : L.length = LA.length + LB.length := by
        have h1 : LB = L.filter (fun p => !decide (p ∈ A)) := by
          refine List.filter_congr fun p hp => ?_
          rcases Finset.mem_union.mp (hLAB p hp) with hpA | hpB
          · have hpnotB : p ∉ B := Finset.disjoint_left.mp hdisj hpA
            simp [hpA, hpnotB]
          · have hpnotA : p ∉ A := Finset.disjoint_right.mp hdisj hpB
            simp [hpB, hpnotA]
        rw [h1]
        have := list_length_filter_add_not (fun p => decide (p ∈ A)) L
        simpa [LA] using this.symm
      have hLA_cup : IsCup LA := isCup_sublist List.filter_sublist hcup
      have hLB_cup : IsCup LB := isCup_sublist List.filter_sublist hcup
      -- Pull back LA to P via scaleYEquiv⁻¹
      have hLA_le : LA.length ≤ m + 1 := by
        let LA' := LA.map (scaleYEquiv ε hε_ne).symm
        have hLA'_mem : ∀ p ∈ LA', p ∈ P := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hqA : q ∈ A := of_decide_eq_true (List.mem_filter.mp hq).2
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqA
          have : (scaleYEquiv ε hε_ne).symm (fA r) = r := by
            apply pt_ext <;> simp [fA, scaleYEquiv, hε_ne]
          rwa [this]
        have hLA'_cup : IsCup LA' := by
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_map]
            exact hLA_cup.1
          · intro i j k hi hj hk hij hjk
            simp only [LA', List.length_map] at hi hj hk
            simp only [LA', List.getElem_map]
            have hsc : ∀ p q : ℝ², slope ((scaleYEquiv ε hε_ne).symm p) ((scaleYEquiv ε hε_ne).symm q) =
                ε⁻¹ * slope p q := by
              intro p q; unfold slope scaleYEquiv
              simp only [LinearEquiv.coe_symm_mk, mkPt_zero, mkPt_one]
              ring
            rw [hsc, hsc]
            exact mul_lt_mul_of_pos_left (hLA_cup.2 i j k hi hj hk hij hjk) (inv_pos.mpr hε_pos)
        have := hPcup LA' hLA'_mem hLA'_cup
        simpa [LA'] using this
      -- Pull back LB to P via fB⁻¹
      have hLB_le : LB.length ≤ m + 1 := by
        let invB : ℝ² → ℝ² := fun p => mkPt (p 0 - T) (ε⁻¹ * (p 1 - T))
        let LB' := LB.map invB
        have hLB'_mem : ∀ p ∈ LB', p ∈ P := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hqB : q ∈ B := of_decide_eq_true (List.mem_filter.mp hq).2
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqB
          have : invB (fB r) = r := by
            apply pt_ext <;> simp [invB, fB, hε_ne]
          rwa [this]
        have hLB'_cup : IsCup LB' := by
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_map]
            exact hLB_cup.1.imp fun h => by simp [invB]; linarith
          · intro i j k hi hj hk hij hjk
            simp only [LB', List.length_map] at hi hj hk
            simp only [LB', List.getElem_map]
            have hsc : ∀ p q : ℝ², slope (invB p) (invB q) = ε⁻¹ * slope p q := by
              intro p q; unfold slope invB; simp only [mkPt_zero, mkPt_one]; ring
            rw [hsc, hsc]
            exact mul_lt_mul_of_pos_left (hLB_cup.2 i j k hi hj hk hij hjk) (inv_pos.mpr hε_pos)
        have := hPcup LB' hLB'_mem hLB'_cup
        simpa [LB'] using this
      by_cases hLA0 : LA.length = 0
      · omega
      · -- If LA is nonempty, LB has length ≤ 1
        have hLB1 : LB.length ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ LB.length := by omega
          have ha_LA : LA[0]'(by omega) ∈ LA := List.getElem_mem (by omega)
          have hb0_LB : LB[0]'(by omega) ∈ LB := List.getElem_mem (by omega)
          have hb1_LB : LB[1]'(by omega) ∈ LB := List.getElem_mem (by omega)
          have ha_mem : LA[0]'(by omega) ∈ L := (List.mem_filter.mp ha_LA).1
          have haA : LA[0]'(by omega) ∈ A := of_decide_eq_true (List.mem_filter.mp ha_LA).2
          have hb0_mem : LB[0]'(by omega) ∈ L := (List.mem_filter.mp hb0_LB).1
          have hb0B : LB[0]'(by omega) ∈ B := of_decide_eq_true (List.mem_filter.mp hb0_LB).2
          have hb1_mem : LB[1]'(by omega) ∈ L := (List.mem_filter.mp hb1_LB).1
          have hb1B : LB[1]'(by omega) ∈ B := of_decide_eq_true (List.mem_filter.mp hb1_LB).2
          obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp ha_mem
          obtain ⟨ib0, hib0, hb0_eq⟩ := List.mem_iff_getElem.mp hb0_mem
          obtain ⟨ib1, hib1, hb1_eq⟩ := List.mem_iff_getElem.mp hb1_mem
          have hxab0 : L[ia] 0 < L[ib0] 0 := by rw [ha_eq, hb0_eq]; exact hAB_x _ haA _ hb0B
          have hxb01 : L[ib0] 0 < L[ib1] 0 := by
            rw [hb0_eq, hb1_eq]; exact x_lt_of_pairwise hLB_cup.1 (by omega) (by omega) (by omega)
          have hia_lt : ia < ib0 := by
            by_contra h
            rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
            · exact lt_irrefl _ hxab0
            · exact lt_asymm hxab0 (x_lt_of_pairwise hcup.1 hib0 hia hlt)
          have hib_lt : ib0 < ib1 := by
            by_contra h
            rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
            · exact lt_irrefl _ hxb01
            · exact lt_asymm hxb01 (x_lt_of_pairwise hcup.1 hib1 hib0 hlt)
          have hsl := hcup.2 ia ib0 ib1 hia hib0 hib1 hia_lt hib_lt
          rw [ha_eq, hb0_eq, hb1_eq] at hsl
          have h1 := hAB_slope _ haA _ hb0B
          have h2' := (abs_lt.mp (hB_slope _ hb0B _ hb1B
            (fun h => hxb01.ne (by rw [hb0_eq, hb1_eq]; exact congr_arg (fun p : ℝ² => p 0) h)))).2
          linarith
        omega
    · -- Max cap length ≤ m + 2 (symmetric)
      intro L hLAB hcap
      let LA := L.filter (fun p => decide (p ∈ A))
      let LB := L.filter (fun p => decide (p ∈ B))
      have hlen_eq : L.length = LA.length + LB.length := by
        have h1 : LB = L.filter (fun p => !decide (p ∈ A)) := by
          refine List.filter_congr fun p hp => ?_
          rcases Finset.mem_union.mp (hLAB p hp) with hpA | hpB
          · have hpnotB : p ∉ B := Finset.disjoint_left.mp hdisj hpA
            simp [hpA, hpnotB]
          · have hpnotA : p ∉ A := Finset.disjoint_right.mp hdisj hpB
            simp [hpB, hpnotA]
        rw [h1]
        have := list_length_filter_add_not (fun p => decide (p ∈ A)) L
        simpa [LA] using this.symm
      have hLA_cap : IsCap LA := isCap_sublist List.filter_sublist hcap
      have hLB_cap : IsCap LB := isCap_sublist List.filter_sublist hcap
      have hLA_le : LA.length ≤ m + 1 := by
        let LA' := LA.map (scaleYEquiv ε hε_ne).symm
        have hLA'_mem : ∀ p ∈ LA', p ∈ P := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hqA : q ∈ A := of_decide_eq_true (List.mem_filter.mp hq).2
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqA
          have : (scaleYEquiv ε hε_ne).symm (fA r) = r := by
            apply pt_ext <;> simp [fA, scaleYEquiv, hε_ne]
          rwa [this]
        have hLA'_cap : IsCap LA' := by
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_map]
            exact hLA_cap.1
          · intro i j k hi hj hk hij hjk
            simp only [LA', List.length_map] at hi hj hk
            simp only [LA', List.getElem_map]
            have hsc : ∀ p q : ℝ², slope ((scaleYEquiv ε hε_ne).symm p) ((scaleYEquiv ε hε_ne).symm q) =
                ε⁻¹ * slope p q := by
              intro p q; unfold slope scaleYEquiv
              simp only [LinearEquiv.coe_symm_mk, mkPt_zero, mkPt_one]
              ring
            rw [hsc, hsc]
            exact mul_lt_mul_of_pos_left (hLA_cap.2 i j k hi hj hk hij hjk) (inv_pos.mpr hε_pos)
        have := hPcap LA' hLA'_mem hLA'_cap
        simpa [LA'] using this
      have hLB_le : LB.length ≤ m + 1 := by
        let invB : ℝ² → ℝ² := fun p => mkPt (p 0 - T) (ε⁻¹ * (p 1 - T))
        let LB' := LB.map invB
        have hLB'_mem : ∀ p ∈ LB', p ∈ P := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hqB : q ∈ B := of_decide_eq_true (List.mem_filter.mp hq).2
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqB
          have : invB (fB r) = r := by
            apply pt_ext <;> simp [invB, fB, hε_ne]
          rwa [this]
        have hLB'_cap : IsCap LB' := by
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_map]
            exact hLB_cap.1.imp fun h => by simp [invB]; linarith
          · intro i j k hi hj hk hij hjk
            simp only [LB', List.length_map] at hi hj hk
            simp only [LB', List.getElem_map]
            have hsc : ∀ p q : ℝ², slope (invB p) (invB q) = ε⁻¹ * slope p q := by
              intro p q; unfold slope invB; simp only [mkPt_zero, mkPt_one]; ring
            rw [hsc, hsc]
            exact mul_lt_mul_of_pos_left (hLB_cap.2 i j k hi hj hk hij hjk) (inv_pos.mpr hε_pos)
        have := hPcap LB' hLB'_mem hLB'_cap
        simpa [LB'] using this
      by_cases hLB0 : LB.length = 0
      · omega
      · have hLA1 : LA.length ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ LA.length := by omega
          have ha0_LA : LA[0]'(by omega) ∈ LA := List.getElem_mem (by omega)
          have ha1_LA : LA[1]'(by omega) ∈ LA := List.getElem_mem (by omega)
          have hb_LB : LB[0]'(by omega) ∈ LB := List.getElem_mem (by omega)
          have ha0_mem : LA[0]'(by omega) ∈ L := (List.mem_filter.mp ha0_LA).1
          have ha0A : LA[0]'(by omega) ∈ A := of_decide_eq_true (List.mem_filter.mp ha0_LA).2
          have ha1_mem : LA[1]'(by omega) ∈ L := (List.mem_filter.mp ha1_LA).1
          have ha1A : LA[1]'(by omega) ∈ A := of_decide_eq_true (List.mem_filter.mp ha1_LA).2
          have hb_mem : LB[0]'(by omega) ∈ L := (List.mem_filter.mp hb_LB).1
          have hbB : LB[0]'(by omega) ∈ B := of_decide_eq_true (List.mem_filter.mp hb_LB).2
          obtain ⟨ia0, hia0, ha0_eq⟩ := List.mem_iff_getElem.mp ha0_mem
          obtain ⟨ia1, hia1, ha1_eq⟩ := List.mem_iff_getElem.mp ha1_mem
          obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.mp hb_mem
          have hxa01 : L[ia0] 0 < L[ia1] 0 := by
            rw [ha0_eq, ha1_eq]; exact x_lt_of_pairwise hLA_cap.1 (by omega) (by omega) (by omega)
          have hxa1b : L[ia1] 0 < L[ib] 0 := by rw [ha1_eq, hb_eq]; exact hAB_x _ ha1A _ hbB
          have hia_lt : ia0 < ia1 := by
            by_contra h
            rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
            · exact lt_irrefl _ hxa01
            · exact lt_asymm hxa01 (x_lt_of_pairwise hcap.1 hia1 hia0 hlt)
          have hib_lt : ia1 < ib := by
            by_contra h
            rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hlt
            · exact lt_irrefl _ hxa1b
            · exact lt_asymm hxa1b (x_lt_of_pairwise hcap.1 hib hia1 hlt)
          have hsl := hcap.2 ia0 ia1 ib hia0 hia1 hib hia_lt hib_lt
          rw [ha0_eq, ha1_eq, hb_eq] at hsl
          have h1 := hAB_slope _ ha1A _ hbB
          have h2' := (abs_lt.mp (hA_slope _ ha0A _ ha1A
            (fun h => hxa01.ne (by rw [ha0_eq, ha1_eq]; exact congr_arg (fun p : ℝ² => p 0) h)))).2
          linarith
        omega

private lemma sum_pow_lt {n K : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (K + 1), n ^ k < n ^ (K + 1) := by
  induction K with
  | zero => simp; omega
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ n (K + 1)]
    have h2 : n ^ (K + 1) * 2 ≤ n ^ (K + 1) * n := Nat.mul_le_mul_left _ hn
    omega

private lemma f_upper_nat {n : ℕ} (hn : 2 ≤ n) :
    f n < n ^ (2 * Nat.clog 2 n + 1) := by
  classical
  let m := Nat.clog 2 n
  have hm_ge : 1 ≤ m := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hn_le : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
  obtain ⟨Pm, hPm_card, hPm_nt, hPm_X, hPm_cup, hPm_cap⟩ := exists_erdos_szekeres_set m
  obtain ⟨P, hPPm, hPcard⟩ := Finset.exists_subset_card_eq (by omega : n ≤ Pm.card)
  have hPnt : NonTrilinear (P : Set ℝ²) := nonTrilinear_subset (Finset.coe_subset.mpr hPPm) hPm_nt
  have hPX : XDistinct P := hPm_X.subset hPPm
  have hfle : f n ≤ numConvexSubsets P := Nat.sInf_le ⟨P, hPcard, hPnt, rfl⟩
  -- Every ConvexIndep subset of P has card ≤ 2 * m
  have hcard_le : ∀ S : Finset ℝ², S ⊆ P → ConvexIndep (S : Set ℝ²) → S.card ≤ 2 * m := by
    intro S hSP hSconv
    by_cases h2 : 2 ≤ S.card
    · obtain ⟨U, D, hUS, hDS, hUcap, hDcup, hsum⟩ :=
        convexIndep_split_cup_cap hSconv (nonTrilinear_subset (Finset.coe_subset.mpr hSP) hPnt)
          (hPX.subset hSP) h2
      have hUle := hPm_cap U (fun p hp => hPPm (hSP (hUS p hp))) hUcap
      have hDle := hPm_cup D (fun p hp => hPPm (hSP (hDS p hp))) hDcup
      omega
    · omega
  let B := (Finset.range (2 * m + 1)).biUnion (fun k => P.powersetCard k)
  have hsub : {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)} ⊆ (B : Set (Finset ℝ²)) := by
    intro S ⟨hSP, hSconv⟩
    simp only [Finset.mem_coe, B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨S.card, Nat.lt_succ_of_le (hcard_le S hSP hSconv), hSP, rfl⟩
  have hncard_le : numConvexSubsets P ≤ B.card := by
    unfold numConvexSubsets
    rw [← Set.ncard_coe_finset B]
    exact Set.ncard_le_ncard hsub B.finite_toSet
  have hB_le : B.card ≤ ∑ k ∈ Finset.range (2 * m + 1), n ^ k := by
    calc B.card ≤ ∑ k ∈ Finset.range (2 * m + 1), (P.powersetCard k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (2 * m + 1), Nat.choose n k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, hPcard]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 1), n ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : Nat.choose n k * k.factorial = n.descFactorial k := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
          have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
          have h3 : 1 ≤ k.factorial := Nat.factorial_pos k
          nlinarith
  exact lt_of_le_of_lt (hfle.trans (hncard_le.trans hB_le)) (sum_pow_lt hn)

/-! ### Putting Lower and Upper Bounds Together -/

private lemma exists_nonTrilinear (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) := by
  let m := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
  obtain ⟨Pm, hPm_card, hPm_nt, _, _, _⟩ := exists_erdos_szekeres_set m
  obtain ⟨P, hPPm, hPcard⟩ := Finset.exists_subset_card_eq (by omega : n ≤ Pm.card)
  exact ⟨P, hPcard, nonTrilinear_subset (Finset.coe_subset.mpr hPPm) hPm_nt⟩

private lemma f_mem_set (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ numConvexSubsets P = f n := by
  have hne : {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      numConvexSubsets P = m}.Nonempty := by
    obtain ⟨P, hcard, hnt⟩ := exists_nonTrilinear n
    exact ⟨numConvexSubsets P, P, hcard, hnt, rfl⟩
  exact Nat.sInf_mem hne

private lemma real_log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

private lemma real_log_two_lt : Real.log 2 < (0.7 : ℝ) := by
  have := Real.log_two_lt_d9
  linarith

end Proof

/--
Erdős proved in [Er78c] that there exist constants $c_1,c_2>0$ such that
$$n^{c_1\log n}<f(n)< n^{c_2\log n}.$$
Here $\log$ is the natural logarithm (another base only changes the constants), and $n\geq 2$.
-/
theorem erdos_838.variants.erdos_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (c₁ * Real.log n) < f n ∧ (f n : ℝ) < (n : ℝ) ^ (c₂ * Real.log n) := by
  refine ⟨1 / 1000, 10, by norm_num, by norm_num, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hlog2_le : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  constructor
  · -- Lower bound
    obtain ⟨P, hPcard, hPnt, hPeq⟩ := Proof.f_mem_set n
    by_cases hsmall : n < 2 ^ 16
    · have hfn_ge : n + 1 ≤ f n := by
        rw [← hPeq, ← hPcard]
        exact Proof.numConvexSubsets_ge_trivial P
      have hlog_lt : Real.log n < 16 := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ (16 : ℕ) := by exact_mod_cast hsmall
        have h2 : Real.log n < Real.log ((2 : ℝ) ^ (16 : ℕ)) := Real.log_lt_log hn_pos h1
        rw [Real.log_pow] at h2
        push_cast at h2
        have := Proof.real_log_two_lt
        linarith
      have hexp_lt : (1 / 1000 : ℝ) * Real.log n < 1 := by linarith
      calc (n : ℝ) ^ ((1 / 1000 : ℝ) * Real.log n)
          < (n : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hexp_lt
        _ = (n : ℝ) := Real.rpow_one _
        _ < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
        _ ≤ (f n : ℝ) := by exact_mod_cast hfn_ge
    · have hge16 : 2 ^ 16 ≤ n := not_lt.mp hsmall
      have hlog2_ge : 16 ≤ Nat.log 2 n := by
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hge16
      let m := Nat.log 2 n / 4
      have hm2 : 2 ≤ m := by omega
      have hM2_le : (4 ^ m) ^ 2 ≤ n := by
        have h1 : (4 ^ m) ^ 2 = 2 ^ (4 * m) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          congr 1; ring
        rw [h1]
        calc 2 ^ (4 * m) ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hsq : n ^ m ≤ (f n) ^ 2 := by
        rw [← hPeq]
        exact Proof.numConvexSubsets_sq_ge hm2 hPcard hPnt hM2_le
      -- Show (1/1000) * log n < m / 2
      have hlogn_lt : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
        have h2 := Real.log_lt_log hn_pos h1
        rwa [Real.log_pow] at h2
      have hexp : (1 / 1000 : ℝ) * Real.log n < (m : ℝ) / 2 := by
        have hlt2 := Proof.real_log_two_lt
        have hm_ge : (Nat.log 2 n : ℝ) - 3 ≤ 4 * (m : ℝ) := by
          have h1 : (Nat.log 2 n : ℝ) ≤ (4 * m + 3 : ℕ) := by
            exact_mod_cast (by omega : Nat.log 2 n ≤ 4 * m + 3)
          push_cast at h1
          linarith
        have hnat : (16 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog2_ge
        push_cast at hlogn_lt
        nlinarith
      have hrpow_lt : (n : ℝ) ^ ((1 / 1000 : ℝ) * Real.log n) < (n : ℝ) ^ ((m : ℝ) / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hexp
      have hfn_ge : (n : ℝ) ^ ((m : ℝ) / 2) ≤ (f n : ℝ) := by
        have hsq_r : ((n : ℝ) ^ ((m : ℝ) / 2)) ^ 2 ≤ (f n : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ ((m : ℝ) / 2)) 2,
              ← Real.rpow_mul (le_of_lt hn_pos)]
          have : (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) := by norm_num
          rw [this, Real.rpow_natCast]
          exact_mod_cast hsq
        nlinarith [Real.rpow_nonneg (le_of_lt hn_pos) ((m : ℝ) / 2),
          (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ f n)]
      exact lt_of_lt_of_le hrpow_lt hfn_ge
  · -- Upper bound
    have hf_lt : (f n : ℝ) < (n : ℝ) ^ (2 * Nat.clog 2 n + 1 : ℕ) := by
      exact_mod_cast Proof.f_upper_nat hn
    rw [← Real.rpow_natCast] at hf_lt
    have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
      have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) n).le
      have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h3 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
        have := Real.log_le_log (by positivity) h2
        rwa [Real.log_pow] at this
      have h4 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 :=
        (le_div_iff₀ (by linarith [Proof.real_log_two_gt])).mpr h3
      have h1' : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hexp_le : ((2 * Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 10 * Real.log n := by
      have hgt2 := Proof.real_log_two_gt
      have hlog_gt : (0.69 : ℝ) < Real.log n := by linarith
      have hdiv : Real.log n / Real.log 2 ≤ Real.log n / 0.69 := by
        exact div_le_div_of_nonneg_left (le_of_lt hlog_pos) (by norm_num) (le_of_lt hgt2)
      have hdiv_eq : Real.log n / (0.69 : ℝ) = (100 / 69 : ℝ) * Real.log n := by ring
      push_cast
      linarith
    exact lt_of_lt_of_le hf_lt (Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) hexp_le)

end Erdos838
