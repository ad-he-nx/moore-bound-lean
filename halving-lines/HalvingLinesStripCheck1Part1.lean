module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk8 : stripCertificateChunkCheck30 1 stripCertificate1 2048 = true := by
  decide +kernel

theorem stripCertificate1_chunk9 : stripCertificateChunkCheck30 1 stripCertificate1 2304 = true := by
  decide +kernel

theorem stripCertificate1_chunk10 : stripCertificateChunkCheck30 1 stripCertificate1 2560 = true := by
  decide +kernel

theorem stripCertificate1_chunk11 : stripCertificateChunkCheck30 1 stripCertificate1 2816 = true := by
  decide +kernel

theorem stripCertificate1_chunk12 : stripCertificateChunkCheck30 1 stripCertificate1 3072 = true := by
  decide +kernel

theorem stripCertificate1_chunk13 : stripCertificateChunkCheck30 1 stripCertificate1 3328 = true := by
  decide +kernel

theorem stripCertificate1_chunk14 : stripCertificateChunkCheck30 1 stripCertificate1 3584 = true := by
  decide +kernel

theorem stripCertificate1_chunk15 : stripCertificateChunkCheck30 1 stripCertificate1 3840 = true := by
  decide +kernel

end HalvingLines
