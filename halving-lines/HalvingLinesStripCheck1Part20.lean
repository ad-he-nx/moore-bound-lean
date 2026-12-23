module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk160 : stripCertificateChunkCheck30 1 stripCertificate1 40960 = true := by
  decide +kernel

theorem stripCertificate1_chunk161 : stripCertificateChunkCheck30 1 stripCertificate1 41216 = true := by
  decide +kernel

theorem stripCertificate1_chunk162 : stripCertificateChunkCheck30 1 stripCertificate1 41472 = true := by
  decide +kernel

theorem stripCertificate1_chunk163 : stripCertificateChunkCheck30 1 stripCertificate1 41728 = true := by
  decide +kernel

theorem stripCertificate1_chunk164 : stripCertificateChunkCheck30 1 stripCertificate1 41984 = true := by
  decide +kernel

theorem stripCertificate1_chunk165 : stripCertificateChunkCheck30 1 stripCertificate1 42240 = true := by
  decide +kernel

theorem stripCertificate1_chunk166 : stripCertificateChunkCheck30 1 stripCertificate1 42496 = true := by
  decide +kernel

theorem stripCertificate1_chunk167 : stripCertificateChunkCheck30 1 stripCertificate1 42752 = true := by
  decide +kernel

end HalvingLines
