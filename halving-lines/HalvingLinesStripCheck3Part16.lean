module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk128 : stripCertificateChunkCheck30 3 stripCertificate3 32768 = true := by
  decide +kernel

theorem stripCertificate3_chunk129 : stripCertificateChunkCheck30 3 stripCertificate3 33024 = true := by
  decide +kernel

theorem stripCertificate3_chunk130 : stripCertificateChunkCheck30 3 stripCertificate3 33280 = true := by
  decide +kernel

theorem stripCertificate3_chunk131 : stripCertificateChunkCheck30 3 stripCertificate3 33536 = true := by
  decide +kernel

theorem stripCertificate3_chunk132 : stripCertificateChunkCheck30 3 stripCertificate3 33792 = true := by
  decide +kernel

theorem stripCertificate3_chunk133 : stripCertificateChunkCheck30 3 stripCertificate3 34048 = true := by
  decide +kernel

theorem stripCertificate3_chunk134 : stripCertificateChunkCheck30 3 stripCertificate3 34304 = true := by
  decide +kernel

theorem stripCertificate3_chunk135 : stripCertificateChunkCheck30 3 stripCertificate3 34560 = true := by
  decide +kernel

end HalvingLines
